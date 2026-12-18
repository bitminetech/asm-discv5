import ImportedProofs.Discv5OnHandshake.ARM64PutArgs

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.ARM64 (table slotData slotAddress context request endpointBytes needle endpoint readSlot)
open Arm64 (State)
open DeriveKeys.ARM64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

open OnMessagePacket (Retained retained_outside local_slice saves saves_inside childArea)
open SessionPut.ExpectedARM64 (Frame)

theorem put_frame (v : l.Valid d) (call : AtChild base l q .put s)
    (args : PutArgs l s) (data : Cache l i s.mem)
    (frame : Frame s t) :
    Retain l (chosenSlot l i) s.mem t.mem ∧
    PacketEncode.SameBytes s.mem t.mem (OnMessagePacket.saves l) := by
  have slot := chosen_inside v i
  have unchanged (a : Word) (h : Retained l a) (outside : ¬(chosenSlot l i).Contains a) :
      t.mem.read8 a = s.mem.read8 a := by
    apply Crypto.ARM64.Imported.read8_of_cell
    apply frame.2
    · intro hit
      exact retained_outside (depth := 96) v (by decide) call.sp h
        (DeriveKeys.ARM64.ofWithin _ (local_slice (depth := 96) v (by decide) call.sp).2.1 hit)
    · intro hit
      apply retained_outside (depth := 192) v (by decide) call.sp h
      have offset : s.sp - 96#64 - 96#64 = s.sp - 192#64 := by rw [BitVec.sub_sub]; rfl
      simp only [Baseline.Region.Contains,offset] at hit
      exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 96 ≤ 192) _)⟩
    · rw [put_selected args data]
      exact fun hit => outside (DeriveKeys.ARM64.ofWithin _ slot.1 hit)
  exact ⟨fun a hit => unchanged a (.inl hit),(saves_inside v).1,
    fun a hit => unchanged a (.inr hit) (fun bad =>
      v.stackState a ⟨(saves_inside v).2 _ hit,slot.2 _ bad⟩)⟩

end Discv5.OnHandshake.ARM64
