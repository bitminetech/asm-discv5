import Proofs.Discv5ShellReceiveMacOSX86Lazy
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

def resolveSlot (base api : Val) (i : Image UInt8) (memory : Mem) : Mem :=
  memory.writeSize .q (rebaseAddress base i.pointerSlot) api

structure BinderEntry (base binder : Val) (i : Image UInt8) (s : Cpu) : Prop where
  executing : s.rip = binder
  live : s.ms = none
  cookie : s.mem.readSize .q s.regs.rsp = rebaseAddress base intelCookie
  index : s.mem.readSize .q (s.regs.rsp + 8) = BitVec.ofNat 64 i.bindIndex

/-- The Intel dyld binder removes the cookie and bind index pushed by the
actual helper. It leaves the active return word and the native argument
registers in place while transferring control to the resolved API. -/
def binderReturn (base api : Val) (i : Image UInt8) (s : Cpu) : Cpu :=
  {s with
    rip := api
    regs := {s.regs with rsp := s.regs.rsp + 16}
    mem := resolveSlot base api i s.mem}

theorem binder_resolves (base api : Val) (i : Image UInt8) (s : Cpu) :
    (binderReturn base api i s).mem.readSize .q (rebaseAddress base i.pointerSlot) = api :=
  read_write_word _ _ _

theorem binder_arguments (base api : Val) (i : Image UInt8) (s : Cpu) :
    let t := binderReturn base api i s
    t.rip = api ∧ t.regs.rsp = s.regs.rsp + 16 ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rcx = s.regs.rcx ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem binder_preserves_word (base api address : Val) (i : Image UInt8) (s : Cpu)
    (separate : ∀ j < 8, ∀ k < 8,
      address + BitVec.ofNat 64 j ≠ rebaseAddress base i.pointerSlot + BitVec.ofNat 64 k) :
    (binderReturn base api i s).mem.readSize .q address = s.mem.readSize .q address := by
  apply Mem.readN_congr
  intro j within
  exact writeN_outside _ _ _ _ 8 (separate j within)

theorem helper_binder_entry (base binder : Val) (i : Image UInt8) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = rebaseAddress base i.helper)
    (common : canonical (rebaseAddress base intelCommon) = true)
    (target : canonical binder = true)
    (pointer : (lazyStack base i s).readSize .q (rebaseAddress base intelBinderSlot) = binder)
    (helperLive : ((lazyHelper i).foldl (fun t instruction => step instruction t) s).ms = none) :
    BinderEntry base binder i ((lazyHelper i).foldl (fun t instruction => step instruction t) s) := by
  obtain ⟨executing, memory, stack, _⟩ := lazy_helper base binder i s live pc common target pointer
  refine ⟨executing, helperLive, ?_, ?_⟩
  · rw [memory, stack]
    exact read_write_word _ _ _
  · rw [memory, stack]
    have offset : s.regs.rsp - 16 + 8 = s.regs.rsp - 8 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [offset]
    unfold lazyStack
    calc
      _ = (s.mem.writeSize .q (s.regs.rsp - 8) (BitVec.ofNat 64 i.bindIndex)).readSize
          .q (s.regs.rsp - 8) := by
        apply Mem.readN_congr
        intro j within
        apply writeN_outside
        intro k inside
        change j < 8 at within
        change k < 8 at inside
        have jNat : (BitVec.ofNat 64 j).toNat = j := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have kNat : (BitVec.ofNat 64 k).toNat = k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        intro equal
        have values : BitVec.ofNat 64 k = BitVec.ofNat 64 j + 8 := by
          rw [← offset, BitVec.add_assoc, BitVec.add_right_inj] at equal
          exact equal.symm.trans (BitVec.add_comm ..)
        have eqNat := congrArg BitVec.toNat values
        rw [BitVec.toNat_add, kNat, jNat] at eqNat
        change k = (j + 8) % 2^64 at eqNat
        rw [Nat.mod_eq_of_lt (by omega)] at eqNat
        omega
      _ = _ := read_write_word _ _ _

theorem binder_peer_word {base binder : Val} {i : Image UInt8} {s : Cpu}
    (entry : BinderEntry base binder i s) (peer : Mem) (synchronized : ∀ a,
      (∃ k < 16, a = s.regs.rsp + BitVec.ofNat 64 k) → peer.read a = s.mem.read a) :
    BinderEntry base binder i {s with mem := peer} := by
  constructor
  · exact entry.executing
  · exact entry.live
  · calc
    peer.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply Mem.readN_congr
      intro j within
      change j < 8 at within
      exact synchronized _ ⟨j, by omega, rfl⟩
    _ = _ := entry.cookie
  · calc
    peer.readSize .q (s.regs.rsp + 8) = s.mem.readSize .q (s.regs.rsp + 8) := by
      apply Mem.readN_congr
      intro j within
      change j < 8 at within
      apply synchronized
      refine ⟨8 + j, by omega, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    _ = _ := entry.index

end Discv5.ShellReceive.MacOS.X86_64
