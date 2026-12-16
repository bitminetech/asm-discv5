import Models.Discv5PacketEncodeCheck

namespace Discv5.PacketEncode

/-- The three continuations have ISA-specific landing sites. ARM64 carries
the error code into one epilogue. The other two ISAs have separate entries. -/
def landing {α : Type} (invalid short : α) (write : BitVec 64 → BitVec 64 → α)
    (flag count message capacity : BitVec 64) : α :=
  match authWord flag count with
  | none => invalid
  | some n =>
    let header := n+39#64
    let total := wireTotal flag header message
    if 1280#64 < total then invalid else if capacity < 24#64 then short
    else if capacity-24#64 < total then short else write header total

def exitCode := landing (6#64) (1#64) (fun _ _ => 0#64)

theorem landing_map {α β : Type} (f : α → β) (invalid short : α)
    (write : BitVec 64 → BitVec 64 → α) (flag count message capacity : BitVec 64) :
    f (landing invalid short write flag count message capacity) =
      landing (f invalid) (f short) (fun h t => f (write h t)) flag count message capacity := by
  unfold landing
  cases authWord flag count <;> simp [apply_ite f]

end Discv5.PacketEncode
