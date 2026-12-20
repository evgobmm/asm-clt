module

public import ASMCLT.Heat.SlotRanks
public import ASMCLT.Heat.ContactBond

@[expose] public section

noncomputable section
/-! A deleted step creates a new blocked rise or removes a blocked lowering
at the adjacent site. At a corner, append that site to the other arm. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

open Moves Contour

variable {n : ℕ} {S : Finset Lattice} {M N : ASM n} {p q : Lattice}

def PinGain (S : Finset Lattice) (M N : ASM n) (p : Lattice) : Prop :=
  (barredUp S N p ∧ ¬ barredUp S M p) ∨ (barredDown S M p ∧ ¬ barredDown S N p)

theorem PinGain.site (h : PinGain S M N p) : p ∈ sites n := by
  rcases h with h|h <;> exact h.1.1.1

private theorem append_rise (h : Fixed S M N) (hp : Rise N p)
    (he : table N p = table M p) (hq : p ≤ q) (ht : table M q = table M p)
    (hn : ¬ (reach M q ⊆ S ∧ p ∈ S)) : barredUp S N p := by
  refine ⟨hp,fun hs => hn ⟨?_,hs (mem_filter.mpr ⟨Moves.subset hp.1,le_rfl,rfl⟩)⟩⟩
  intro z hz
  by_contra hu
  obtain ⟨hb,hle,hz⟩ := mem_filter.mp hz
  exact hu (hs (mem_filter.mpr ⟨hb,hq.trans hle,by rw [← h z hb hu,hz,ht,he]⟩))

private theorem append_fall (h : Fixed S M N) (hp : Fall M p)
    (he : table M p = table N p) (hq : q ≤ p) (ht : table N q = table N p)
    (hn : ¬ (past N q ⊆ S ∧ p ∈ S)) : barredDown S M p := by
  refine ⟨hp,fun hs => hn ⟨?_,hs (mem_filter.mpr ⟨Moves.subset hp.1,le_rfl,rfl⟩)⟩⟩
  intro z hz
  by_contra hu
  obtain ⟨hb,hle,hz⟩ := mem_filter.mp hz
  exact hu (hs (mem_filter.mpr ⟨hb,hle.trans hq,by rw [h z hb hu,hz,ht,he]⟩))

namespace FlatSlot

variable {u v : FlatSlot n}

private theorem distinct (u : FlatSlot n) : u.lo ≠ u.hi := by
  intro he
  have h := u.raised
  rw [he] at h
  omega

private theorem same_ends (ha : v.lo = u.lo) (hb : v.hi = u.hi) :
    v.start = u.start ∧ v.finish = u.finish := by
  have h := v.link
  rw [ha,hb] at h
  exact linked_endpoints h u.link

theorem South.pin (h : South u v) (hs : u.pos-ex ∈ sites n) (hfix : Fixed S u.lo u.hi)
    (hn : ¬ (reach v.lo v.start ⊆ S ∧ (v.lo = u.lo → u.pos-ex ∈ S) ∧
      (v.hi = u.hi → u.pos+ey ∈ S))) : PinGain S u.lo u.hi (u.pos-ex) := by
  have hoff (z : Lattice) (hz : z ∈ Moves.box n) (he : z.1 < u.pos.1) :
      table u.hi z = table u.lo z := by
    have ha : z ∉ reach u.lo u.start := fun hu =>
      he.not_ge ((u.south_row h.test).symm.le.trans (u.between hu).1.1)
    rw [u.link.change z hz,ite_eq_right ha,add_zero]
  have eq := hoff _ (Moves.subset hs) (by simp [ex])
  have hf : ¬frontFlat u.hi (u.pos-ex) := by
    intro ht
    have := ht.1
    rw [sub_add_cancel,eq,u.back.1,u.raised] at this
    omega
  have hu : ¬barredUp S u.lo (u.pos-ex) := fun hg => hg.1.2.2 h.test
  cases h with
  | contact _ _ he hy =>
    refine .inr ⟨⟨by rw [← he,← hy]; exact v.link.down,fun ht => hn ⟨?_,?_,?_⟩⟩,
      fun hg => hf hg.1.2.1⟩
    · rw [v.link.same,he,hy]; exact ht
    · exact fun a => (v.distinct (a.trans he.symm)).elim
    · exact fun a => (u.distinct (he.symm.trans a)).elim
  | pair _ _ _ he hx =>
    refine .inl ⟨⟨by rw [← he,← hx]; exact v.link.up,fun ht => hn ⟨?_,?_,?_⟩⟩,hu⟩
    · rw [he,hx]; exact ht
    · exact fun a => (u.distinct (a.symm.trans he)).elim
    · exact fun a => (v.distinct (he.trans a.symm)).elim
  | corner ht hb _ hx he hv hp =>
    have hr : Rise u.hi (u.pos-ex) := by
      obtain ⟨ha,hb',_⟩ := neighbors hs
      refine ⟨hs,⟨?_,?_⟩,hf⟩
      · rw [hoff _ ha (by simp [ex]),eq,hb.1]
      · rw [hoff _ hb' (by simp [ex,ey]),eq,hb.2]
    refine .inl ⟨append_rise (q := u.pos-ex+ey) hfix hr eq (by simp [Prod.le_def,ey])
      ht.2 ?_,hu⟩
    rintro ⟨hm,hi⟩
    apply hn
    refine ⟨by rw [he,hv,hp]; exact hm,fun _ => hi,fun hh => ?_⟩
    have hq := (same_ends he hh).1
    rw [hv,hp,hx] at hq
    simp [Prod.ext_iff,ex,ey] at hq

theorem West.pin (h : West u v) (hfix : Fixed S u.lo u.hi)
    (hn : ¬ (reach v.lo v.start ⊆ S ∧ (v.lo = u.lo → u.pos-ex ∈ S) ∧
      (v.hi = u.hi → u.pos+ey ∈ S))) : PinGain S u.lo u.hi (u.pos+ey) := by
  have hs := u.west_site h.test
  have hoff (z : Lattice) (hz : z ∈ Moves.box n) (he : u.pos.2 < z.2) :
      table u.lo z = table u.hi z := by
    have ha : z ∉ reach u.lo u.start := fun hu =>
      he.not_ge ((u.between hu).2.2.trans (u.west_column h.test).le)
    rw [u.link.change z hz,ite_eq_right ha,add_zero]
  have eq := hoff _ (Moves.subset hs) (by simp [ey])
  have hb : ¬backFlat u.lo (u.pos+ey) := by
    intro ht
    have := ht.2
    rw [add_sub_cancel_right,eq,u.front.2,u.raised] at this
    omega
  have hd : ¬barredDown S u.hi (u.pos+ey) := fun hg => hg.1.2.2 h.test
  cases h with
  | contact _ _ he hx =>
    refine .inl ⟨⟨by rw [← he,← hx]; exact v.link.up,fun ht => hn ⟨?_,?_,?_⟩⟩,
      fun hg => hb hg.1.2.1⟩
    · rw [he,hx]; exact ht
    · exact fun a => (u.distinct (a.symm.trans he)).elim
    · exact fun a => (v.distinct (he.trans a.symm)).elim
  | pair _ _ _ he hy =>
    refine .inr ⟨⟨by rw [← he,← hy]; exact v.link.down,fun ht => hn ⟨?_,?_,?_⟩⟩,hd⟩
    · rw [v.link.same,he,hy]; exact ht
    · exact fun a => (v.distinct (a.trans he.symm)).elim
    · exact fun a => (u.distinct (he.symm.trans a)).elim
  | corner ht hf _ hx he hv hp =>
    have hr : Fall u.lo (u.pos+ey) := by
      obtain ⟨_,_,ha,hb'⟩ := neighbors hs
      refine ⟨hs,⟨?_,?_⟩,hb⟩
      · rw [hoff _ ha (by simp [ex,ey]),eq,hf.1]
      · rw [hoff _ hb' (by simp [ey]),eq,hf.2]
    refine .inr ⟨append_fall (q := u.pos+ey-ex) hfix hr eq (by simp [Prod.le_def,ex])
      ht.1 ?_,hd⟩
    rintro ⟨hm,hi⟩
    apply hn
    refine ⟨by rw [v.link.same,he,hv,hp]; exact hm,fun hh => ?_,fun _ => hi⟩
    have hq := (same_ends hh he).2
    rw [hv,hp,hx] at hq
    simp [Prod.ext_iff,ex,ey] at hq

/-- The tag records whether the obstruction is the boundary, south, or west. -/
def tag (u : FlatSlot n) : ℕ :=
  if u.pos.1 = 1 then 0 else if frontFlat u.lo (u.pos-ex) then 1 else 2

def offset : ℕ → Lattice
  | 0 => 0
  | 1 => -ex
  | _ => ey

theorem tag_lt (u : FlatSlot n) : u.tag < 3 := by
  unfold tag
  split_ifs <;> decide

theorem terminal_charge {W : ASM n} {x y : Board S W} (h : x ≤ y)
    (lo : u.lo = x.val) (hi : u.hi = y.val)
    (hn : ∀ v, Step u v → ¬ (reach v.lo v.start ⊆ S ∧ (v.lo = u.lo → u.pos-ex ∈ S) ∧
      (v.hi = u.hi → u.pos+ey ∈ S))) :
    u.pos + offset u.tag ∈ sites n ∧ 1 ≤ flatCharge x y (u.pos + offset u.tag) := by
  by_cases hb : u.pos.1 = 1
  · have hd : deltaAt x.val y.val u.pos = 1 := by
      simp [deltaAt,← lo,← hi,u.raised]
    rw [tag,ite_eq_left hb,offset,add_zero]
    refine ⟨u.site,?_⟩
    rw [flatCharge,ite_eq_left hb,hd]
    split_ifs <;> norm_num
  have hfix : Fixed S u.lo u.hi := by rw [lo,hi]; exact (Board.raise h).fixed
  have hg : PinGain S u.lo u.hi (u.pos + offset u.tag) := by
    rw [tag,ite_eq_right hb]
    split
    · next hf =>
      have hs : u.pos-ex ∈ sites n := by
        have := interior.mp u.site
        simp [interior,ex]
        omega
      obtain ⟨v,hv⟩ := u.south_exists hs hf
      rw [offset,← sub_eq_add_neg]
      exact hv.pin hs hfix (hn v (.inl hv))
    · next hf =>
      obtain ⟨v,hv⟩ := u.west_exists (not_not.mp (u.source_test.not.mp hf))
      exact hv.pin hfix (hn v (.inr hv))
  rw [lo,hi] at hg
  refine ⟨hg.site,?_⟩
  have hd : 0 ≤ deltaAt x.val y.val (u.pos + offset u.tag) :=
    sub_nonneg.mpr (Int.cast_le.mpr (h _ (Moves.subset hg.site)))
  unfold flatCharge
  rcases hg with hg|hg <;> rw [ite_eq_left hg] <;> split_ifs <;> linarith only [hd]

end FlatSlot
end AlternatingHeight.Heat

end

noncomputable section
/-! Each reflected contact is charged at most three times. Summing the
four directional drifts gives twice the area drift. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Slot

open Moves

variable {n : ℕ} {S : Finset Lattice} {W : ASM n} {I : Type} [Fintype I]
    (z : I → Edge (Board S W) → ℝ) (a : I → ℝ)
    (hz : ∀ (F : Board S W → ℝ) i, ∑ e, z i e * (Board.rank S W).graph.d F e = 0)

private def contact (s : Slot S W) : Reflection × ℕ × Lattice :=
  (s.R,s.u.tag,s.u.pos + FlatSlot.offset s.u.tag)

private def charge (e : Edge (Board S W)) (b : Reflection × ℕ × Lattice) :=
  flatCharge (b.1.lower e.lo e.hi) (b.1.upper e.lo e.hi) b.2.2

private theorem contact_inj {s t : Slot S W} (he : s.e = t.e) (hc : contact s = contact t) :
    s = t := by
  simp only [contact,Prod.mk.injEq] at hc
  obtain ⟨hr,ht,hp⟩ := hc
  rw [ht] at hp
  exact ext_pos he hr (add_right_cancel hp)

include hz in
theorem terminal_cost (via : Slot S W → Edge (Board S W)) (e : Edge (Board S W)) :
    SlotRoute.hits (route via).terminal e ≤ 6 * (Board.rank S W).graph.kappa z a e := by
  let G := univ.filter fun s => (route via).terminal s = some e
  have hg : SlotRoute.hits (route via).terminal e = (#G : ℝ) := by
    unfold SlotRoute.hits G
    congr 3
  rw [hg]
  have ht (s : Slot S W) (hs : s ∈ G) : s.step = none ∧ s.e = e := by
    have hm := (mem_filter.mp hs).2
    change (if s.step = none then some s.e else none) = some e at hm
    split at hm
    · exact ⟨by assumption,Option.some.inj hm⟩
    · contradiction
  let B := Reflection.rules ×ˢ (range 3 ×ˢ sites n)
  have hc (s : Slot S W) (hs : s ∈ G) : contact s ∈ B ∧ 1 ≤ charge e (contact s) := by
    rw [← (ht s hs).2]
    obtain ⟨hp,hq⟩ := FlatSlot.terminal_charge (s.R.edge S W s.e).lt.le s.lo s.hi
      ((step_none s).mp (ht s hs).1)
    exact ⟨mem_product.mpr ⟨s.rule,mem_product.mpr ⟨mem_range.mpr s.u.tag_lt,hp⟩⟩,hq⟩
  have hinj : Set.InjOn contact (↑G : Set (Slot S W)) :=
    fun s hs t hu => contact_inj ((ht s hs).2.trans (ht t hu).2.symm)
  have hk := Board.drift_nonneg e.lt.le
  have hm : (1:ℝ) ≤ (Board.rank S W).copies e.lo e.hi := by
    change (1:ℝ) ≤ if e.hi.area - e.lo.area ≤ 1 then 2 else 1
    split <;> norm_num
  calc
    (#G : ℝ) = ∑ _s ∈ G, (1:ℝ) := by simp
    _ ≤ ∑ s ∈ G, charge e (contact s) := sum_le_sum fun s hs => (hc s hs).2
    _ = ∑ b ∈ G.image contact, charge e b := (sum_image hinj).symm
    _ ≤ ∑ b ∈ B, charge e b := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr fun s hs => (hc s hs).1
      · intro b hb _
        exact flatCharge_nonneg (b.1.lower_le_upper.mpr e.lt.le)
          (mem_product.mp (mem_product.mp hb).2).2
    _ = 3 * ∑ R ∈ Reflection.rules, flatDrift (R.lower e.lo e.hi) (R.upper e.lo e.hi) := by
      simp [B,charge,sum_product,flatDrift,sum_const,mul_sum]
    _ ≤ 6 * (Board.rank S W).graph.kappa z a e := by
      rw [Rank.kappa_val _ _ _ hz]
      have hl := le_mul_of_one_le_left hk hm
      rw [Board.drift e.lt.le] at hl ⊢
      linarith only [hl]

end AlternatingHeight.Heat.Slot

end

noncomputable section
/-! Assembly of the diffusive Poincaré inequality, including arbitrary pins. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat

variable {n : ℕ} {S : Finset Lattice} {W : ASM n}
  {e f : Edge (Board S W)}

local notation "𝓡" => Board.rank S W

def ShortRoute (e f g : Edge (Board S W)) : Prop :=
  Via e f g ∧ (e = g ∨ 1/2 ≤ (𝓡).graph.link (𝓡).z (𝓡).coeff e g) ∧
    (g = f ∨ 1/2 ≤ (𝓡).graph.link (𝓡).z (𝓡).coeff g f)

theorem ShortRoute.one (h : 1/2 ≤ (𝓡).graph.link (𝓡).z (𝓡).coeff e f) :
    ∃ g, ShortRoute e f g :=
  ⟨e,Or.inl rfl,Or.inl rfl,Or.inr h⟩

theorem ShortRoute.contact {ρ : Lattice → Prop}
    (h : ((e.hi = f.lo ∧ Contact ρ e.lo f.hi) ∨ (f.hi = e.lo ∧ Contact ρ f.lo e.hi)) ∧
      Board.Admits ρ e.lo e.hi ∧ Board.Admits ρ f.lo f.hi) : ∃ g, ShortRoute e f g := by
  have ht : Route 𝓡 e f := by
    rcases h with ⟨⟨a,b⟩|⟨a,b⟩,c,d⟩
    · exact b.route a c d
    · exact Route.symm 𝓡 (b.route a d c)
  obtain ⟨g,hg,he,hf⟩ := ht
  have hh : (1:ℝ)/2 ≤ 1 := by norm_num
  exact ⟨g,hg,he.imp_right hh.trans,hf.imp_right hh.trans⟩

namespace Slot

theorem short {s t : Slot S W} (h : s.step = some t) :
    ∃ g, ShortRoute s.e t.e g := by
  obtain ⟨hr,hs,ha⟩ := step_eq.mp h
  have h₁ : (s.R.edge S W t.e).lo.val = t.u.lo := by rw [hr]; exact t.lo.symm
  have h₂ : (s.R.edge S W t.e).hi.val = t.u.hi := by rw [hr]; exact t.hi.symm
  have half : (1:ℝ)/2 ≤ 1 := by norm_num
  rcases hs with hs|hs
  · cases hs with
    | contact _ _ a b =>
      exact ShortRoute.contact (s.R.south_contact s.lo.symm s.hi.symm h₁ h₂ a b)
    | pair _ _ a b c _ _ _ d =>
      exact ShortRoute.one (half.trans (s.R.south_pair_link s.lo.symm s.hi.symm h₁ h₂ a d c b))
    | corner a b c d k l p =>
      exact ShortRoute.one (s.R.south_corner_link s.lo.symm s.hi.symm h₁ h₂ a b c d k l p (ha.1 k))
  cases hs with
  | contact _ _ a b =>
    exact ShortRoute.contact (s.R.west_contact s.lo.symm s.hi.symm h₁ h₂ a b)
  | pair _ _ a b c _ _ _ d =>
    exact ShortRoute.one (half.trans (s.R.west_pair_link s.lo.symm s.hi.symm h₁ h₂ a d c b))
  | corner a b c d k l p =>
    exact ShortRoute.one (s.R.west_corner_link s.lo.symm s.hi.symm h₁ h₂ a b c d k l p (ha.2 k))

theorem charged :
    ∃ via, (𝓡).graph.SlotCharges (𝓡).z (𝓡).coeff (route via) (1/2) 144 6 := by
  have pick (s : Slot S W) : ∃ g, ∀ t, s.step = some t → ShortRoute s.e t.e g := by
    cases h : s.step with
    | none => exact ⟨s.e,by simp⟩
    | some t =>
      obtain ⟨g,hg⟩ := short h
      exact ⟨g,fun t' e => (Option.some.inj e) ▸ hg⟩
  choose via hv using pick
  exact ⟨via,by norm_num,(𝓡).M_nonpos, Board.kappa_nonneg _ _ (𝓡).curl,
    fun s t h => (hv s t h).2, load_le via (fun s t h => (hv s t h).1),
    terminal_cost _ _ (𝓡).curl via⟩

end Slot

namespace Board

theorem marked_gap (q : Edge (Board S W) → ℝ) :
    ∑ e, (𝓡).graph.mass e * q e ^ 2 ≤
      9216 * (n:ℝ)^2 * (𝓡).graph.form (𝓡).z (𝓡).coeff q := by
  obtain ⟨via,h⟩ := Slot.charged (S := S) (W := W)
  have hq := (𝓡).graph.slot_marked h (Slot.ranks via) q
  norm_num [max_def] at hq
  convert hq using 2
  ring

theorem gap (F : Board S W → ℝ) (hF : ∑ x, F x = 0) :
    ∑ x, F x ^ 2 ≤ 9216 * (n:ℝ)^2 * (𝓡).graph.energy F := by
  apply (𝓡).graph.poincare (𝓡).connected _ F hF
  intro u
  simpa only [Network.energy,Network.form_d _ _ _ (𝓡).curl] using marked_gap ((𝓡).graph.d u)

end Board
end AlternatingHeight.Heat

end

noncomputable section
/-! Localized mark length. Either pair of opposite directional rules supplies
exactly the physical multiplicities, including the double singleton. -/

open ASM.Paper.Surface Finset
open scoped Classical

namespace AlternatingHeight.Heat.Board

open Moves Contour

variable {n : ℕ} {S T : Finset Lattice} {W : ASM n} {D : ℤ} {G : Lattice → ℤ}

private def visits (T : Finset Lattice) (e : Edge (Board S W)) :=
  ∑ p ∈ sites n, (if p ∈ T then (1:ℝ) else 0) * deltaAt e.lo.val e.hi.val p

private theorem visits_flat {e : Edge (Board S W)} (h : FlatRule e) :
    visits T e = #((reach e.lo.val h.rise).filter (· ∈ T)) := by
  have he : (sites n).filter (fun p => p ∈ reach e.lo.val h.rise ∧ p ∈ T) =
      (reach e.lo.val h.rise).filter (· ∈ T) := by
    ext p
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun k => reach_inside h.linked.up k.1)
  rw [visits,← he,← sum_boole]
  apply sum_congr rfl
  intro p hp
  rw [deltaAt,h.linked.change p (Moves.subset hp)]
  split_ifs <;> simp_all

private theorem flat_visits (S : Finset Lattice) (W : ASM n) (h : ThinLabel n T D G) :
    (∑ e : Edge (Board S W), (if FlatRule e then (1:ℝ) else 0) * visits T e) ≤
      (n:ℝ) * D * Fintype.card (ASM n) := by
  let f (e : Edge (Board S W)) : Mark n :=
    (e.lo.val, if h : FlatRule e then h.rise else 0)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  apply le_trans _ h.starts_le
  apply sum_le_sum_of_injOn f
  · intro e he g hg heq
    have a := (mem_filter.mp he).2
    have b := (mem_filter.mp hg).2
    have hx : e.lo.val = g.lo.val := congrArg Prod.fst heq
    have hp : a.rise = b.rise := by simpa [f,a,b] using congrArg Prod.snd heq
    have hl := a.linked
    rw [hx,hp] at hl
    exact Edge.ext (Board.ext hx) (Board.ext (hl.unique b.linked).1)
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have a := (mem_filter.mp he).2
    apply Moves.start.mpr
    simpa [f,a] using a.linked.up
  · intro e he
    have a := (mem_filter.mp he).2
    simp [visits_flat a,f,a]
  · intro p _ _
    positivity

private theorem visits_reflect (R : Reflection) (e : Edge (Board S W)) :
    visits T e = visits (R.free n T) (R.edge S W e) := by
  have hs : (sites n).image (R.site n) = sites n := by
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact R.site_sites.mpr hq
    · exact fun hp => ⟨_,R.site_sites.mpr hp,R.site_site n p⟩
  unfold visits
  conv_rhs => rw [← hs,sum_image (R.site_inj n).injOn]
  apply sum_congr rfl
  intro p hp
  simp only [R.site_free,R.edge_lo,R.edge_hi,deltaAt,← Int.cast_sub,
    R.delta _ _ (Moves.subset hp)]

private theorem rule_visits (S : Finset Lattice) (W : ASM n) (R : Reflection)
    (h : ThinLabel n (R.free n T) D G) :
    (∑ e : Edge (Board S W), (if FlatRule (R.edge S W e) then (1:ℝ) else 0) * visits T e) ≤
      (n:ℝ) * D * Fintype.card (ASM n) := by
  apply le_trans _ (flat_visits (R.free n S) (R.asm W) h)
  apply le_of_eq
  apply Fintype.sum_equiv (R.edge S W)
  intro e
  rw [visits_reflect R e]

private def forwardRule (b : Bool) : Reflection := if b then .col else .id
private def reverseRule (b : Bool) : Reflection := if b then .row else .half

private theorem opposite (b : Bool) (e : Edge (Board S W)) :
    (rank S W).copies e.lo e.hi =
      (if FlatRule ((forwardRule b).edge S W e) then (1:ℝ) else 0) +
      (if FlatRule ((reverseRule b).edge S W e) then 1 else 0) := by
  obtain ⟨p,d,l,h⟩ := e.chain.straight
  simp only [h.copies, ((forwardRule b).edge_straight h).flat_iff,
    ((reverseRule b).edge_straight h).flat_iff]
  by_cases hl : l = 1
  · norm_num [hl]
  rcases h.dir with rfl|rfl|rfl|rfl <;> cases b <;>
    norm_num [hl,forwardRule,reverseRule,Reflection.dir,Reflection.vec,Reflection.neg,
      ex,ey,Prod.ext_iff]

theorem thin_length (S : Finset Lattice) (W : ASM n)
    (h : ThinLabel n T D G ∨ ThinLabel n (Reflection.col.free n T) D G) :
    (∑ e : Edge (Board S W), (rank S W).graph.mult e *
      ∑ p ∈ sites n, (if p ∈ T then (1:ℝ) else 0) * deltaAt e.lo.val e.hi.val p) ≤
      2 * (n:ℝ) * D * Fintype.card (ASM n) := by
  obtain ⟨b,hb⟩ : ∃ b, ThinLabel n ((forwardRule b).free n T) D G := by
    rcases h with h|h
    · refine ⟨false,?_⟩
      change ThinLabel n (T.image id) D G
      simpa using h
    · exact ⟨true,h⟩
  have hr : Reflection.half.free n ((forwardRule b).free n T) = (reverseRule b).free n T := by
    cases b <;> simp [Reflection.free,image_image,Function.comp_def,Reflection.site,
      forwardRule,reverseRule,rev] <;> rfl
  have hf := hb.flip
  rw [hr] at hf
  change (∑ e : Edge (Board S W), (rank S W).copies e.lo e.hi * visits T e) ≤ _
  simp only [opposite b,add_mul,sum_add_distrib]
  refine (add_le_add (rule_visits S W (forwardRule b) hb)
    (rule_visits S W (reverseRule b) hf)).trans_eq ?_
  ring

theorem thin_mass (W : ASM n)
    (h : ThinLabel n T D G ∨ ThinLabel n (Reflection.col.free n T) D G) :
    (∑ e : Edge (Board (sites n) W), (rank (sites n) W).graph.mult e *
      ∑ p ∈ sites n, (if p ∈ T then (1:ℝ) else 0) * deltaAt e.lo.val e.hi.val p) ≤
      2 * (n:ℝ) * D * Fintype.card (Board (sites n) W) := by
  rw [Fintype.card_congr (full W)]
  exact thin_length _ _ h

end AlternatingHeight.Heat.Board
