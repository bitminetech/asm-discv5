import Proofs.Discv5ShellReceiveMacOSChanges

namespace Discv5.ShellReceive.MacOS

theorem ByteEdits.from_end {P : ByteEdits → Prop} (xs : ByteEdits)
    (nil : P []) (append_singleton : ∀ ys w, P ys → P (ys ++ [w])) : P xs := by
  suffices h : ∀ ys : ByteEdits, P ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons w ys ih =>
    rw [List.reverse_cons]
    exact append_singleton _ w ih

end Discv5.ShellReceive.MacOS
