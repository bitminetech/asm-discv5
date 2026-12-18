import ImportedProofs.Discv5OnHandshake.ARM64PartyEntry

namespace Discv5.OnHandshake.ARM64
open Arm64
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.ARM64 (Entry ImageLoaded size continuation source destination)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : State}

open AES128GHASH.RV64 (octets)
open OnMessagePacket (saves saves_inside Retained resumeSP resume_call)
open PacketEncode (SameBytes)
open Discv5.Copy.ARM64 (Completed Observation kept Granted readBytes kept_status)
open DeriveKeys.ARM64 (copy_octets ofWithin)

structure Copied (base : Word) (l : Layout) (q : Pointers) (side : Party)
    (s t : State) (es : List Observation) : Prop where
  entry : Entry s
  run : Completed s t es
  count : es.length = 28
  kept : kept t = kept s
  pc : t.pc = (sitePC base (resumeSite side.port))
  sp : t.sp = (resumeSP l)
  live : t.status = .Running
  ctx : Context q t
  cursor : t.readReg64 .x0 = ((side.dst l).base + 32)
  data : Moved l side s.mem t.mem
  frame : SameBytes s.mem t.mem (OnMessagePacket.saves l)

theorem party_run (v : l.Valid d) (arch : l.isa = .arm64)
    (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side s) :
    ∃ t es, Copied base l q side s t es := by
  have entry := party_entry v call work state host
  have proof := _root_.ARM64.discv5_copy.equal
  obtain ⟨dst,src,len⟩ := party_args call work state
  have outputRoom := (side.bounds v).2.1
  have width := (side.widths l).2
  have saved := saves_inside v
  obtain ⟨t,es,done,_,steps,_⟩ := proof.termination _ entry
  obtain ⟨_,outside,_⟩ := proof.memorySafety _ _ _ entry done
  obtain ⟨cursor,data⟩ := proof.reference _ _ _ entry done
  obtain ⟨pc,regs⟩ := proof.abi _ _ _ entry done
  have n : size s = 32 := by rw [size,len]; rfl
  have rest (a : Word) (_ : Retained l a) (miss : ¬(side.dst l).Contains a) :
      t.mem.read8 a = s.mem.read8 a := by
    unfold Memory.read8
    rw [outside]
    rw [destination,dst,n,← width]
    exact fun h => miss (ofWithin _ outputRoom.1 h)
  refine ⟨t,es,entry,done,?_,regs,?_,?_,(kept_status regs).trans call.live,
    ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_,⟨?_,fun a h => rest a (.inl h)⟩,saved.1,?_⟩
  · rw [steps,n]
  · exact pc.trans call.link
  · exact (congrArg (fun z : State => z.sp) regs).trans
      (call.sp.trans (resume_call (l := l) (by rw [arch]; decide)).1.symm)
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 28)) regs).trans call.args.1.work
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 21)) regs).trans call.args.1.state
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 19)) regs).trans call.args.1.slot
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 20)) regs).trans call.args.1.key
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 23)) regs).trans call.args.1.flag
  · exact (congrArg (fun z : State => z.readReg64 (.gpr 22)) regs).trans call.args.1.sender
  · change destination t = _
    rw [cursor,destination,dst,n]; rfl
  · change readBytes t.mem (s.readReg64 .x0) (size s) =
      readBytes s.mem (s.readReg64 .x1) (size s) at data
    rw [dst,src,n] at data
    rw [copy_octets,copy_octets,data]
  · intro a h
    exact rest a (.inr h) (fun hit => v.stackScratch a ⟨saved.2 a h,outputRoom.2 a hit⟩)

end Discv5.OnHandshake.ARM64
