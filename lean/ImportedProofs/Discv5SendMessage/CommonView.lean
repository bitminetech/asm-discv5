import ImportedProofs.Discv5SendMessage.Prelude
import ImportedProofs.Discv5SendMessage.Outcome

namespace Discv5.SendMessage

/-- These are the public session-search decisions, message extent and
    available action storage. No key, entropy, payload or counter appears. -/
structure PublicChoice (i k : Input) : Prop where
  occupied : ∀ n < 256, ((i.sessions n).slot.marker != 0#64) = ((k.sessions n).slot.marker != 0#64)
  tests : ∀ n < 256,
    (Reference.byteEqual (i.sessions n).slot.identifier i.idByte 32 == 1#64) =
    (Reference.byteEqual (k.sessions n).slot.identifier k.idByte 32 == 1#64)
  found : selected i = selected k
  size : (material i).message.size = (material k).message.size
  capacity : i.capacity = k.capacity
  used : i.used = k.used

end Discv5.SendMessage
