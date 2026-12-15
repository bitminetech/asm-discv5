import Proofs.Discv5ShellReceiveMacOSX86Binder
import Proofs.Discv5ShellReceiveMacOSX86ImportRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Binding

variable {base binder : Val} {i : Image UInt8} {u v w : Cpu} {m n : Mem}

structure Mapping (base binder : Val) (i : Image UInt8) (m : Mem) : Prop where
  member : i ∈ intelImages
  lazySlot : i.eager = false
  image : ∀ a bytes ins, (a,bytes,ins) ∈ importCode i → loaded m (rebaseAddress base a) bytes
  binderSlot : m.readSize .q (rebaseAddress base intelBinderSlot) = binder
  common : canonical (rebaseAddress base intelCommon) = true
  target : canonical binder = true

def Separate (base : Val) (i : Image UInt8) (p : Val) :=
  (∀ a bytes ins, (a,bytes,ins) ∈ importCode i → ∀ j < bytes.length, ∀ k < 8,
    rebaseAddress base a + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 k) ∧
  (∀ j < 8, ∀ k < 8,
    rebaseAddress base intelBinderSlot + BitVec.ofNat 64 j ≠ p + BitVec.ofNat 64 k)

theorem Mapping.write (a : Mapping base binder i m) {p : Val} (sep : Separate base i p)
    (value : Val) : Mapping base binder i (m.writeSize .q p value) := by
  refine ⟨a.member,a.lazySlot,?_,?_,a.common,a.target⟩
  · intro address bytes ins code j hj
    exact (writeN_outside m p _ value 8 (sep.1 address bytes ins code j hj)).trans
      (a.image address bytes ins code j hj)
  · exact (read_word_unchanged _ fun j hj =>
      writeN_outside m p _ value 8 (sep.2 j hj)).trans a.binderSlot

theorem rebase_add (base a n : Val) :
    rebaseAddress base (a+n) = rebaseAddress base a + n := by
  simp only [rebaseAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [BitVec.add_comm n]

def Steps (base : Val) (i : Image UInt8) (u v : Cpu) (count : Nat) :=
  ∃ tr, ImportedExec base i u tr v ∧ tr.length = count

theorem Steps.prepend {count : Nat} {address : Val} {bytes : List UInt8} {ins : Instr}
    (a : Mapping base binder i u.mem) (code : (address,bytes,ins) ∈ importCode i)
    (live : u.ms = none) (pc : u.rip = rebaseAddress base address)
    (stepEq : step ins u = w) (tail : Steps base i w v count) : Steps base i u v (count+1) := by
  obtain ⟨tr,run,n⟩ := tail
  exact ⟨_,import_retire a.member code live pc (a.image _ _ _ code) (stepEq.symm ▸ run),
    by rw [List.length_cons,n]⟩

theorem Steps.last {address : Val} {bytes : List UInt8} {ins : Instr}
    (a : Mapping base binder i u.mem) (code : (address,bytes,ins) ∈ importCode i)
    (live : u.ms = none) (pc : u.rip = rebaseAddress base address)
    (stepEq : step ins u = v) : Steps base i u v 1 :=
  Steps.prepend a code live pc stepEq (count := 0) ⟨[],.done _,rfl⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
