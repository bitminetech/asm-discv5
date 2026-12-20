import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordRoundX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {i : Nat} {e : EntrySet.Entry} {part : Part} {history : List RoundEvents}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RLPBytes.X86_64 (Authority output)
variable {s t u : Cpu} {events : RoundEvents} {trace : List RLPBytes.X86_64.Access}
    {auth : Authority}

theorem return_write (m : Mem) (work pc : Val) :
    LocalWrite work true (byteView m) (byteView (m.writeSize .q (work-8#64) pc)) := by
  constructor
  · intro q off
    have away : ∀ j < 8, q ≠ work - 8#64 + BitVec.ofNat 64 j :=
      fun j hj eq => off (.inr ⟨rfl,j,hj,eq⟩)
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  · intro q;rfl
  · intro a size
    have stable (u v : Mem) : (byteView u).canRead a size = (byteView v).canRead a size := by
      have perm (p : Val) : (byteView u).perm p = (byteView v).perm p := rfl
      have lazyFlag (p : Val) : (byteView u).isLazyFree p = (byteView v).isLazyFree p := rfl
      have p (q : Val) (n : Nat) : (byteView u).allPerm (·.r) q n = (byteView v).allPerm (·.r) q n := by
        induction n generalizing q with
        | zero => rfl
        | succ _ ih => simp only [Arm64.Memory.allPerm,perm,ih]
      have f (q : Val) (n : Nat) : (byteView u).allNoLazyFree q n = (byteView v).allNoLazyFree q n := by
        induction n generalizing q with
        | zero => rfl
        | succ _ ih => simp only [Arm64.Memory.allNoLazyFree,lazyFlag,ih]
      rw [Arm64.Memory.canRead,Arm64.Memory.canRead,p,f]
    exact fun h => (stable _ _).trans h

theorem FieldRun.local_write (run : FieldRun auth l base state work x sk i e part s u t trace)
    (g : LoopGrant auth base state work) : LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  have fit := (run.pos.iteration.part part).2.1
  have ptr : (output u).base = work + BitVec.ofNat 64 (part.prefix x i e).length := run.pos.cursor
  rw [run.done.memory,ptr,write_projection]
  refine Update.trans (n := byteView u.mem) ?_ (RecordBuild.local_write _ _ _ _ _ (by omega))
  have canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset l part.edge)) = true := by
    have h := g.codeCanonical 0 (by decide)
    simp only [BitVec.add_zero] at h
    cases part <;> exact h
  have prep := field_args part s run.live
  have eq := run.code
  rw [Crypto.Poly1305.X86_64.execute_append] at eq
  have called : u = enter part.edge l base (execute (args part) s) :=
    eq.symm.trans (enter_effect _ _ _ _ prep.live run.atCall canonicalEntry)
  rw [called]
  change LocalWrite work true (byteView s.mem) (byteView ((execute (args part) s).mem.writeSize .q
    ((execute (args part) s).regs.rsp - 8#64) _))
  rw [prep.memory,prep.stack,run.sp]
  exact return_write _ _ _

theorem Round.local_write (run : Round auth l base state work x sk i e s events t)
    (g : LoopGrant auth base state work) : LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  cases run with
  | @pair a b c d key value start test first second =>
    have inside := (List.getElem?_eq_some_iff.mp first.pos.iteration.present).choose
    have small : x.entries.length ≤ 16 := start.table.valid.1
    obtain ⟨stay,idx,_⟩ := gate_effect start.live start.atPC g.branchEnd start.table start.stateReg
      start.index (by omega)
    have current := start.keep stay test (idx.trans start.index)
    have stable := (locate_effect current.live current.atPC current.stateReg current.index (by omega)).1
    have kept := (advance_effect second.next.live second.next.atPC g.branchLoop second.next.index).1
    have fields := (first.local_write g).trans (second.local_write g)
    rw [stable.memory,stay.memory] at fields
    rw [kept.memory]
    exact fields

theorem Rounds.local_write (run : Rounds auth l base state work x sk s i history t)
    (g : LoopGrant auth base state work) : LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  induction run with
  | zero => exact Update.refl _ _
  | succ prev it one ih => exact ih.trans (one.local_write g)

end Discv5.RecordBuild.X86_64
