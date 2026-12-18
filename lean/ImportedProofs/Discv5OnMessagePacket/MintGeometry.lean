import Reference.Discv5OnMessagePacket

namespace Discv5.OnMessagePacket

/-- The public inputs that determine the length of a challenge creation
    call. No keys, random bytes or pre-existing stack cells occur here. -/
structure MintGeometry where
  base : Word
  stack : Word
  link : Word
  scratch : Word
  state : Word
  slot : Word
  occupied : Fin NodeFind.slotCount → Bool
  found : Option Nat

end Discv5.OnMessagePacket
