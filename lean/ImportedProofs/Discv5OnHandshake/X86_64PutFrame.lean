import ImportedProofs.Discv5OnHandshake.X86_64PutArgs

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open OnMessagePacket (Retained retained_outside local_slice saves saves_inside childArea)
open SessionPut.ExpectedX86_64 (Frame)

theorem put_frame (v : l.Valid d) (call : AtChild base l q .put s)
    (args : PutArgs l s) (data : Cache l i (byteView s.mem))
    (frame : Frame s t) :
    Retain l (chosenSlot l i) (byteView s.mem) (byteView t.mem) ∧
    PacketEncode.SameBytes (byteView s.mem) (byteView t.mem) (saves l) := by
  have slot := chosen_inside v i
  have unchanged (a : Word) (h : Retained l a) (outside : ¬(chosenSlot l i).Contains a) :
      (byteView t.mem).read8 a = (byteView s.mem).read8 a := by
    apply frame a (retained_outside (depth := 128) v (by decide) call.sp h)
    unfold SessionPut.ExpectedX86_64.outputSlot
    rw [put_selected args data]
    exact outside
  exact ⟨fun a hit => unchanged a (.inl hit),(saves_inside v).1,
    fun a hit => unchanged a (.inr hit) (fun bad =>
      v.stackState a ⟨(saves_inside v).2 _ hit,slot.2 _ bad⟩)⟩

end Discv5.OnHandshake.X86_64
