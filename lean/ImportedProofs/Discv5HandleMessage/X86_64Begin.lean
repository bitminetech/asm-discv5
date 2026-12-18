import ImportedProofs.Discv5HandleMessage.X86_64Tag

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def beginState (base : Address) (n offset : Nat) (tag : UInt8) (s : Cpu) :=
  tagState base offset tag (headState base n s)

theorem begin_run (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.regs.rdi = l.scratch.base)
    (h : Incoming l (byteView s.mem) plaintext offset)
    (valid : canonical (sitePC initial.rip 71) = true)
    (size : 0 < body.size)
    (split : plaintext.data.toList = tag :: body.data.toList) :
    Replay initial.rip (continuation initial) s
      (headTrace initial.rip l ++ tagTrace initial.rip l offset) (beginState initial.rip plaintext.size offset tag s) ∧
    Cursor initial 16 (beginState initial.rip plaintext.size offset tag s) := by
  have large : ¬ plaintext.size < 2 := by have := (h.unpack split).2.2; omega
  obtain ⟨a,t⟩ := head_run entry cur arg h valid
  rw [if_neg large] at t
  have ptr : s.regs.rdi + 5472 = l.plaintext.base := by rw [arg]; rfl
  obtain ⟨b,u⟩ := tag_run entry t ptr h split
  exact ⟨a.append b,u⟩

private theorem decCount (n : Nat) : BitVec.ofNat 64 (n+1) + (-1) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem fromHeader (base : Address) (n : Nat) (s : Cpu) :
    let t := headState base n s
    t.regs.r15 = s.regs.rdi ∧ t.regs.rbp = BitVec.ofNat 64 n ∧ t.mem = s.mem :=
  ⟨rfl,rfl,rfl⟩

private theorem afterOffset (base word : Address) (s : Cpu) :
    let t := payloadBaseState base word s
    t.regs.r15 = s.regs.r15 ∧ t.regs.rbp = s.regs.rbp ∧ t.mem = s.mem :=
  ⟨rfl,rfl,rfl⟩

private theorem body_regs (pc1 pc2 pc3 v dx dy : Address) (s : Cpu) :
    let u := movePC s .r13 v pc1
    let w := movePC u .r12 (u.regs.r15 + dx) pc2
    let t := movePC w .rax (w.regs.rbp + dy) pc3
    t.regs.r12 = s.regs.r15 + dx ∧ t.regs.rax = s.regs.rbp + dy ∧
    t.regs.r13 = v ∧ t.mem = s.mem :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem afterByte (base : Address) (tag : UInt8) (s : Cpu) :
    let t := bodyState base (messageTagState base tag.toBitVec s)
    t.regs.r12 = s.regs.r15 + 9384 ∧ t.regs.rax = s.regs.rbp + (-1) ∧
    t.regs.r13 = tag.toBitVec.zeroExtend 64 ∧ t.mem = s.mem :=
  body_regs (sitePC base 14) (sitePC base 15) (sitePC base 16) (tag.toBitVec.zeroExtend 64) 9384 (-1) s

private theorem fromTag (base : Address) (offset : Nat) (tag : UInt8) (s : Cpu) :
    let t := tagState base offset tag s
    t.regs.r12 = s.regs.r15 + 9384 ∧ t.regs.rax = s.regs.rbp + (-1) ∧
    t.regs.r13 = tag.toBitVec.zeroExtend 64 ∧ t.mem = s.mem := by
  obtain ⟨work,count,mem⟩ := afterOffset base (BitVec.ofNat 64 offset) s
  obtain ⟨dst,len,kind,after⟩ := afterByte base tag (payloadBaseState base (BitVec.ofNat 64 offset) s)
  rw [work] at dst
  rw [count] at len
  exact ⟨dst,len,kind,after.trans mem⟩

theorem begin_args (base : Address) (n offset : Nat) (tag : UInt8) (s : Cpu) :
    let t := beginState base (n+1) offset tag s
    t.regs.r12 = s.regs.rdi + 9384 ∧
    t.regs.rax = BitVec.ofNat 64 n ∧
    t.regs.r13 = tag.toBitVec.zeroExtend 64 ∧ t.mem = s.mem := by
  obtain ⟨work,count,mem⟩ := fromHeader base (n+1) s
  obtain ⟨dst,len,kind,after⟩ := fromTag base offset tag (headState base (n+1) s)
  rw [work] at dst
  rw [count,decCount] at len
  exact ⟨dst,len,kind,after.trans mem⟩

end Discv5.HandleMessage.X86_64
