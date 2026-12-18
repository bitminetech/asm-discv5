import ImportedProofs.Discv5OnHandshake.RISCV64PartyEntry

namespace Discv5.OnHandshake.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.RISCV64 (Entry CodeLoaded LinuxBoundary Placement codeRegion pointer sourcePointer count link input output)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : Machine}

open AES128GHASH.RV64 (octets)
open OnMessagePacket (saves saves_inside Retained resumeSP resume_call)
open PacketEncode (SameBytes)
open Discv5.Copy.RISCV64 (Call Kept Access inputBytes virtualMemory disclosed outputBacking)
open PacketEncode.RISCV64 (ramView)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def copyMap (p : Bucket.RISCV64.Placement) : Placement :=
  ⟨p.physical,p.executable,p.writable,p.readable,p.ordinary⟩

variable {p : Bucket.RISCV64.Placement}

theorem copy_octets (s : Machine) (addr : Word) (n : Nat) :
    octets (ramView p s) addr n =
      (inputBytes (copyMap p) s n addr).map UInt8.ofBitVec := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [inputBytes,List.map_cons,← ih]
    rw [octets,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [List.cons.injEq]
    constructor
    · simp only [BitVec.add_zero]
      rfl
    · unfold octets
      apply List.map_congr_left
      intro i _
      have shift : addr + BitVec.ofNat 64 (i + 1) = addr + 1 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1 : Word)]
        rfl
      simp only [Function.comp_apply,shift]
      rfl

def NoAlias (l : Layout) (p : Bucket.RISCV64.Placement) :=
  ∀ a b, Retained l a → l.scratch.Contains b → p.physical a = p.physical b → a = b

structure Copied (base : Word) (l : Layout) (q : Pointers) (side : Party) (p : Bucket.RISCV64.Placement)
    (s t : Machine) (es : List Access) : Prop where
  entry : Entry (copyMap p) (childPC base (targetChild side.port)) s
  run : Call (childPC base (targetChild side.port)) s t es
  count : es.length = 226
  kept : Kept s t
  pc : t.regs.get? .PC = some (sitePC base (resumeSite side.port))
  sp : t.regs.get? .x2 = some (resumeSP l)
  ctx : Context q t
  cursor : t.regs.get? .x10 = some ((side.dst l).base + 32)
  data : Moved l side (ramView p s) (ramView p t)
  frame : SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l)

theorem party_run (v : l.Valid d) (arch : l.isa = .riscv64)
    (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side (copyMap p) s) (aliasing : NoAlias l p) :
    ∃ t es, Copied base l q side p s t es := by
  have entry := party_entry v call work state host
  have proof := _root_.RISCV64.discv5_copy.equal
  obtain ⟨dst,src,len⟩ := party_args call work state
  have outputRoom := (side.bounds v).2.1
  have width := (side.widths l).2
  have saved := saves_inside v
  obtain ⟨⟨t,es,done,steps⟩,_⟩ := proof.termination _ _ _ entry
  obtain ⟨_,_,_,outside,_⟩ := proof.memorySafety _ _ _ _ _ entry done
  obtain ⟨data,cursor⟩ := proof.reference _ _ _ _ _ entry done
  obtain ⟨regs,sp,pc⟩ := proof.abi _ _ _ _ _ entry done
  have n : (output s).size = 32 := by simp only [output,count,len,Option.getD_some]; rfl
  have r : pointer s = (side.dst l).base := by simp [pointer,dst]
  have rest (a : Word) (owned : Retained l a) (miss : ¬(side.dst l).Contains a) :
      (ramView p t).read8 a = (ramView p s).read8 a := by
    change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
    rw [outside]
    rintro ⟨j,hj,same⟩
    rw [n,← width] at hj
    rw [r] at same
    have inDest := caller_region_contains_offset _ outputRoom.1 j hj
    exact miss ((aliasing a _ owned (outputRoom.2 _ inDest) (BitVec.eq_of_toNat_eq same)).symm ▸ inDest)
  refine ⟨t,es,entry,done,?_,regs,?_,?_,
    ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_,⟨?_,fun a h => rest a (.inl h)⟩,saved.1,?_⟩
  · rw [steps,n]
  · simpa only [link,call.link,Option.getD_some] using pc
  · rw [sp,call.sp,(resume_call (l := l) (by rw [arch]; decide)).1]
  · exact (regs.protectedRegisters .x26 rfl).trans call.args.1.work
  · exact (regs.protectedRegisters .x19 rfl).trans call.args.1.state
  · exact (regs.protectedRegisters .x9 rfl).trans call.args.1.slot
  · exact (regs.protectedRegisters .x18 rfl).trans call.args.1.key
  · exact (regs.protectedRegisters .x21 rfl).trans call.args.1.flag
  · exact (regs.protectedRegisters .x20 rfl).trans call.args.1.sender
  · simpa only [r,count,len,Option.getD_some] using cursor
  · have ni : (input s).size = 32 := n
    simp only [disclosed,Copy.reference,r,n,ni,sourcePointer,src,Option.getD_some] at data
    rw [copy_octets,copy_octets,data]
  · intro a h
    exact rest a (.inr h) (fun hit => v.stackScratch a ⟨saved.2 a h,outputRoom.2 a hit⟩)

end Discv5.OnHandshake.RISCV64
