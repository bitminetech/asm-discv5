import ImportedProofs.Discv5OnHandshake.RISCV64PutArgs

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.RISCV64 (table slotData slotAddress context request endpointBytes needle endpoint scratch statePointer)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)
open PacketEncode.RISCV64 (ramView view_word)
open SessionPut.RISCV64 (readKey writeKey clockValue clock)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

open OnMessagePacket (Retained retained_outside local_slice saves saves_inside childArea)
open SessionPut.RISCV64 (OwnedPhysical)

def PutMapping (p : Placement) (l : Layout) :=
  ∀ a b, Retained l a → (l.stack.Contains b ∨ l.stateArea.Contains b) →
    p.physical a = p.physical b → a = b

theorem put_frame (v : l.Valid d) (call : AtChild base l q .put s)
    (args : PutArgs l s) (data : Cache l i (ramView p s))
    (mapping : PutMapping p l)
    (frame : ∀ phys, ¬OwnedPhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?) :
    Retain l (chosenSlot l i) (ramView p s) (ramView p t) ∧
    PacketEncode.SameBytes (ramView p s) (ramView p t) (saves l) := by
  have slot := chosen_inside v i
  have unchanged (a : Word) (h : Retained l a) (outside : ¬(chosenSlot l i).Contains a) :
      (ramView p t).read8 a = (ramView p s).read8 a := by
    have ptr : SessionPut.RISCV64.stackPointer s = OnMessagePacket.callSP l := by
      simp only [SessionPut.RISCV64.stackPointer,SessionFind.RISCV64.stackPointer,call.sp,Option.getD_some]
    refine congrArg (fun z => Option.getD z 0) (frame _ ?_)
    rintro ⟨b,hb,e⟩
    rcases hb with output | stack
    · unfold SessionPut.RISCV64.outputSlot at output
      rw [put_selected args data] at output
      have hit : (chosenSlot l i).Contains b := output
      exact outside ((mapping a b h (.inr (slot.2 _ hit)) e.symm).symm ▸ hit)
    · have inside := (local_slice (depth := 224) v (by decide) ptr).2.2 b stack
      have eq := mapping a b h (.inl inside) e.symm
      subst b
      exact retained_outside (depth := 224) v (by decide) ptr h stack
  exact ⟨fun a hit => unchanged a (.inl hit),(saves_inside v).1,
    fun a hit => unchanged a (.inr hit) (fun bad =>
      v.stackState a ⟨(saves_inside v).2 _ hit,slot.2 _ bad⟩)⟩

end Discv5.OnHandshake.RISCV64
