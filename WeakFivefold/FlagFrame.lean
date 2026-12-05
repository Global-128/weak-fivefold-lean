module

public import WeakFivefold.StarExtension

@[expose] public section

/-! Put the two dimer midpoints on a horizontal coordinate axis. -/
noncomputable section
namespace Fivefold.FiniteStar
open Real Fivefold.Coordinates Fivefold.Model

variable {b L d : ℝ} {a m p q : E}

theorem midpoint_frame (ha : Axial a) (da : dist a 0 = b) (hb : 0 < b)
    (he : dist m 0 = dist m a) (hm : dist m (pairCenter 0 a) = L) (hl : 0 < L) :
    ∃ G : E ≃ᵢ E, G 0 = tip (-b) ∧ G a = tip b ∧ G m = canon L 0 0 := by
  have h2 : |a 2| = b := (axial_norm ha).symm.trans da
  have ha2 : a 2 ^ 2 = b^2 := by rw [← h2,sq_abs]
  have hmid := axial_bisector ha (dist_pos.mp (da.trans_gt hb)) he
  have hr : m 0 ^ 2 + m 1 ^ 2 = L^2 := by
    have ht := dist_sq_xyz m (pairCenter 0 a)
    rw [hm] at ht
    simp only [pairCenter,PiLp.smul_apply,zero_add,
      smul_eq_mul,ha.1,ha.2,hmid] at ht
    linarith
  let c := m 0 / L
  let s := m 1 / L
  let t := a 2 / b
  have hc : c^2+s^2=1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,hr,div_self (sq_pos_of_pos hl).ne']
  have ht : t^2=1 := by
    unfold t
    rw [div_pow,ha2,div_self (sq_pos_of_pos hb).ne']
  have ta : t*a 2 = b := by
    unfold t
    rw [div_mul_eq_mul_div,← sq,ha2]
    exact (div_eq_iff hb.ne').mpr (by ring)
  let G := (planeIso c s t hc ht).trans (IsometryEquiv.subRight (tip b))
  have gx (z : E) : G z 0 = c*z 0+s*z 1 := by change c*z 0+s*z 1- (0:ℝ) = _; rw [sub_zero]
  have gy (z : E) : G z 1 = s*z 0-c*z 1 := by change s*z 0-c*z 1- (0:ℝ) = _; rw [sub_zero]
  have gz (z : E) : G z 2 = t*z 2 - b/2 := rfl
  have mx : c*m 0+s*m 1=L := by
    unfold c s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (div_eq_iff hl.ne').mpr
    linarith only [hr]
  have my : s*m 0-c*m 1=0 := by unfold c s;ring
  refine ⟨G,?_,?_,?_⟩
  · ext i
    fin_cases i
    · change G 0 0 = (0:ℝ); rw [gx]; simp
    · change G 0 1 = (0:ℝ); rw [gy]; simp
    · change G 0 2 = -b/2; rw [gz]; simp [neg_div]
  · ext i
    fin_cases i
    · change G a 0 = (0:ℝ); rw [gx,ha.1,ha.2]; ring
    · change G a 1 = (0:ℝ); rw [gy,ha.1,ha.2]; ring
    · change G a 2 = b/2; rw [gz,ta]; ring
  · ext i
    fin_cases i
    · exact (gx m).trans mx
    · exact (gy m).trans my
    · change G m 2 = (0:ℝ); rw [gz,hmid]; linarith only [ta]

theorem match_shape (hb : 0 < b) (hl : 0 < L) (hm : pairCenter p q = canon L 0 0)
    (hp : dist p (tip (-b)) = d) (hq : dist q (tip b) = d)
    (hd : d < dist q (tip (-b))) (he : dist p q = b) :
    L ≤ d ∧ ∃ c s, c^2+s^2=1 ∧ 0 ≤ c ∧
      jump L c s (tip (-b)) = p ∧ jump L c s (tip b) = q := by
  have hxy (i : Fin 3) := congrArg (fun v : E => v i) hm
  have x : p 0 + q 0 = 2*L := by
    have h := hxy 0
    change (2:ℝ)⁻¹*(p 0+q 0)=L at h; linarith
  have y : p 1 = -q 1 := by
    have h := hxy 1
    change (2:ℝ)⁻¹*(p 1+q 1)=0 at h; linarith
  have z : p 2 = -q 2 := by
    have h := hxy 2
    change (2:ℝ)⁻¹*(p 2+q 2)=0 at h; linarith
  have a := dist_sq_xyz p (tip (-b))
  have f := dist_sq_xyz q (tip b)
  have g := dist_sq_xyz q (tip (-b))
  have w := dist_sq_xyz p q
  rw [hp] at a
  rw [hq] at f
  rw [he] at w
  simp [tip,canon,y,z] at a f g w
  have uv : p 0 = q 0 := by
    apply mul_right_cancel₀ (show p 0 + q 0 ≠ 0 from x.trans_ne (by positivity))
    linarith only [a,f]
  have qx : q 0 = L := by linarith
  have px := uv.trans qx
  simp [tip,canon] at hd
  have qp : 0 < q 2 := by
    apply pos_of_mul_pos_right _ hb.le
    linarith only [g,f,(sq_lt_sq₀ (hq ▸ dist_nonneg : 0 ≤ d) dist_nonneg).mpr hd]
  have mag : (2*q 2)^2+(2*q 1)^2=b^2 := by rw [uv] at w; linarith
  let c := 2*q 2/b
  let s := 2*q 1/b
  have hc : c^2+s^2=1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,mag,div_self (sq_pos_of_pos hb).ne']
  have eq : c*b = 2*q 2 := div_mul_cancel₀ _ hb.ne'
  have eq' : s*b = 2*q 1 := div_mul_cancel₀ _ hb.ne'
  refine ⟨?_,c,s,hc,by unfold c; positivity,?_,?_⟩
  · apply (sq_le_sq₀ hl.le (hq ▸ dist_nonneg : 0 ≤ d)).mp
    rw [qx] at f
    nlinarith [sq_nonneg (q 2-b/2)]
  · ext i
    fin_cases i <;> simp [jump,tip,canon,px,y,z] <;> linarith
  · ext i
    fin_cases i <;> simp [jump,tip,canon,qx] <;> linarith

end Fivefold.FiniteStar
