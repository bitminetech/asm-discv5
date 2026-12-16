import ImportedProofs.Discv5PacketEncode.X86_64KeepTail
import Proofs.Discv5PacketEncodeX86_64Fork

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

noncomputable def choiceOps (base : Address) (i : Input) (s : Cpu) : LocalTrace :=
  let next : Site := if s.regs.r15 = 1#64 then 144 else 130
  let t := selected s (s.regs.r15) 1 (sitePC base next)
  if i.flag = 1 then compareTrace s .r15 1 .e 90 4 2
  else compareTrace s .r15 1 .e 90 4 2 ++ cipherListTrace base t

noncomputable def decisionOps (base : Address) (i : Input) (s : Cpu) : LocalTrace :=
  tailSlotTrace s ++ choiceOps base i (tailSlotState base s)

structure DecisionRun (base : Address) (p : Children) (calls : CallWords) (g : Grants)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (s : Cpu) (ops : LocalTrace) (t : Cpu) : Prop where
  pc : Cursor base calls 127 s
  regs : BodyRegisters s l i
  stack : s.regs.rsp = f.workingSP
  path : Path base s ops t
  trace : ops = decisionOps base i s

theorem DecisionRun.steps {ops} {t : Cpu}
    (run : DecisionRun base p calls g l f i a s ops t) :
    ops.length = if i.flag = 1 then 3 else 7 := by
  rw [run.trace]
  by_cases who : i.flag = 1
  · simp only [decisionOps,choiceOps,if_pos who]; rfl
  · simp only [decisionOps,choiceOps,if_neg who]; rfl

theorem choose_seal (w : Workspace l f i text)
    (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (canon : ∀ k, canonical (sitePC base k) = true)
    (start : AtBody base p calls g l f i a text 128 s)
    (tail : TailPointer s l f i a) (packet : PacketPrefix (byteView s.mem) l i a) :
    ∃ ops t, Path base s ops t ∧ ops = choiceOps base i s ∧
      Ambient s t ∧
      BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ((i.flag = 1 ∧ AtBody base p calls g l f i a text 144 t ∧ Outputs (byteView t.mem) l i a) ∨
       (i.flag ≠ 1 ∧ AtBody base p calls g l f i a text 134 t ∧ TailPointer t l f i a ∧
        SealReady (byteView t.mem) l f i a)) := by
  let next : Site := if s.regs.r15 = 1#64 then 144 else 130
  let t := selected s (s.regs.r15) 1 (sitePC base next)
  obtain ⟨branch,pc⟩ := sealChoice_path rel start.pc canon
  have keep : Ambient s t := rfl
  have frame : BodyFrame l f text (byteView s.mem) (byteView t.mem) := .refl w _
  have regs : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sp : t.regs.rsp = s.regs.rsp := rfl
  have atNext : AtBody base p calls g l f i a text next t := start.advance arch pc keep frame regs sp
  by_cases who : i.flag = 1
  · have hnext : next = 144 := by
      simp [next,start.regs.flag,who]
    rw [hnext] at atNext
    exact ⟨_,t,branch,(by simp only [choiceOps,if_pos who]),keep,frame,.inl ⟨who,atNext,packet.challenge sizes who⟩⟩
  · have other : i.flag.toBitVec ≠ 1#64 := fun h => who (UInt64.toBitVec_inj.mp h)
    have hnext : next = 130 := by
      simp only [next,start.regs.flag,if_neg other]
    rw [hnext] at atNext
    let u := cipherListState base t
    obtain ⟨path,resume,ambient,preserved,stack⟩ :=
      cipher_block w rel atNext.pc atNext.host.site arch atNext.stack
    obtain ⟨same,ready⟩ :=
      prepare_seal base t w sizes arch atNext.stack packet
    have ptr : TailPointer u l f i a := by
      have ptr : TailPointer t l f i a := tail
      exact ptr.transport same arch atNext.stack (stack.trans atNext.stack)
    exact ⟨_,u,branch.append path,(by simp only [choiceOps,if_neg who]; rfl),
      keep.trans ambient,frame.join same,
      .inr ⟨who,atNext.advance arch resume ambient same preserved stack,ptr,ready⟩⟩

end Discv5.PacketEncode.X86_64
