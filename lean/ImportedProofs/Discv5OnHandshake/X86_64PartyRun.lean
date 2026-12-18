import ImportedProofs.Discv5OnHandshake.X86_64PartyEntry

namespace Discv5.OnHandshake.X86_64
open X86
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.X86_64 (Entry ImageLoaded Grants source destination code stack continuation)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : Cpu}

open AES128GHASH.RV64 (octets)
open OnMessagePacket (saves saves_inside Retained resumeSP resume_call)
open PacketEncode (SameBytes)
open Discv5.Copy.X86_64 (Completed Observation kept Granted readBytes)
open DeriveKeys.X86_64 (copy_octets)
open Crypto.X86_64 (byteView byteView_read)
variable {g : Grants}

structure Copied (base : Word) (l : Layout) (q : Pointers) (side : Party) (g : Grants)
    (s t : Cpu) (es : List Observation) : Prop where
  entry : Entry g s
  run : Completed s t es
  count : es.length = 36
  kept : kept t = kept s
  pc : t.rip = (sitePC base (resumeSite side.port))
  sp : t.regs.rsp = (resumeSP l)
  live : t.ms = none
  df : t.flags.df = false
  ctx : Context q t
  cursor : t.regs.rax = ((side.dst l).base + 32)
  data : Moved l side (byteView s.mem) (byteView t.mem)
  frame : SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l)

theorem party_run (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side g s) :
    ∃ t es, Copied base l q side g s t es := by
  have entry := party_entry v arch call work state host
  have proof := _root_.X86_64.discv5_copy.equal
  obtain ⟨dst,src,len⟩ := party_args call work state
  have outputRoom := (side.bounds v).2.1
  have width := (side.widths l).2
  have saved := saves_inside v
  obtain ⟨⟨t,es,done,live,steps⟩,_⟩ := proof.termination _ _ entry
  obtain ⟨_,outside⟩ := proof.memorySafety _ _ _ _ entry done
  obtain ⟨data,cursor⟩ := proof.reference _ _ _ _ entry done
  obtain ⟨regs,sp,pc⟩ := proof.abi _ _ _ _ entry done
  have n : s.regs.rdx.toNat = 32 := by rw [len]; rfl
  have rest (a : Word) (_ : Retained l a) (miss : ¬(side.dst l).Contains a) :
      (byteView t.mem).read8 a = (byteView s.mem).read8 a := by
    rw [byteView_read,byteView_read]
    apply outside
    rw [destination,dst,n,← width]
    exact miss
  refine ⟨t,es,entry,done,?_,regs,?_,?_,live,done.1.forward call.forward,
    ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_,⟨?_,fun a h => rest a (.inl h)⟩,saved.1,?_⟩
  · rw [steps,n]
  · exact pc.trans call.link
  · rw [sp,call.sp,callSP,resumeSP]
    have bytes : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
    rw [bytes,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  · exact (congrArg (fun z : Cpu => z.regs.r15) regs).trans call.args.1.work
  · exact (congrArg (fun z : Cpu => z.regs.r12) regs).trans call.args.1.state
  · exact (congrArg (fun z : Cpu => z.regs.rbx) regs).trans call.args.1.slot
  · exact (congrArg (fun z : Cpu => z.regs.rbp) regs).trans call.args.1.key
  · exact (congrArg (fun z : Cpu => z.regs.r14) regs).trans call.args.1.flag
  · exact (congrArg (fun z : Cpu => z.regs.r13) regs).trans call.args.1.sender
  · rw [cursor,dst,len]
  · change readBytes t.mem s.regs.rdi s.regs.rdx.toNat =
      readBytes s.mem s.regs.rsi s.regs.rdx.toNat at data
    rw [dst,src,n] at data
    rw [copy_octets,copy_octets,data]
  · intro a h
    exact rest a (.inr h) (fun hit => v.stackScratch a ⟨saved.2 a h,outputRoom.2 a hit⟩)

end Discv5.OnHandshake.X86_64
