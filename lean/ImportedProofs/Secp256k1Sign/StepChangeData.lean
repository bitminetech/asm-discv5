import ImportedProofs.Secp256k1Sign.StepArguments

namespace Discv5.Step

open RecordBuild.Change (ReadByte EventData Request)

variable {m : ReadByte} {load : Word → Word} {buf : OnDatagram.Buffers}
  {arg : Word} {size : Nat} {c : Command}

theorem Arguments.change_data (h : Arguments m load buf arg size c)
    (edge : commandEdge c = .change) :
    ∃ req : Request, arg = buf.event ∧ req.extent ≤ size ∧
      c.writes = some req.writes ∧ EventData m load arg req := by
  cases h with
  | change ptr data fit writes => exact ⟨_,ptr,fit,writes,data⟩
  | packet | peer | query => cases edge

end Discv5.Step
