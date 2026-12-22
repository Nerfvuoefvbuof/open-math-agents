import Wide
import Stage

namespace DiagonalRamseyImpl.Cert
open Twin Real Filter Topology

theorem wide_closed : ClosedFamily (family wide) := by
  have h₁ : Covered wide (sharp ++ heavyAux) := by
    intro x hx _
    have old : Improves (family (sharp ++ heavyAux)) (val x.a) (val x.b) :=
      heavyAux_closed.improve x.real (List.mem_map.mpr ⟨x, hx, rfl⟩)
    filter_upwards [old] with d hd
    filter_upwards [hd] with C hC
    intro n G hf
    apply hC G
    intro y hy
    apply hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨z, List.mem_append_left _ hz, rfl⟩
  exact (h₁.append wide_checks).close

end DiagonalRamseyImpl.Cert
