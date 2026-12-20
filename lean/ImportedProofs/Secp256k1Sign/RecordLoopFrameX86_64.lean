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

theorem FieldRun.state_kept (run : FieldRun auth l base state work x sk i e part s u t trace)
    (g : LoopGrant auth base state work) : StateKept (byteView s.mem) (byteView t.mem) state := by
  have fit := (run.pos.iteration.part part).2.1
  have ptr : (output u).base = work + BitVec.ofNat 64 (part.prefix x i e).length := run.pos.cursor
  rw [run.done.memory,ptr,write_projection]
  refine StateKept.trans (n := byteView u.mem) ?_ (g.toSpace.kept _ _ _ (by omega))
  have canonicalEntry : canonical (base + BitVec.ofInt 64 (targetOffset l part.edge)) = true := by
    have h := g.codeCanonical 0 (by decide)
    simp only [BitVec.add_zero] at h
    cases part <;> exact h
  have prep := field_args part s run.live
  have eq := run.code
  rw [Crypto.Poly1305.X86_64.execute_append] at eq
  have called : u = enter part.edge l base (execute (args part) s) :=
    eq.symm.trans (enter_effect _ _ _ _ prep.live run.atCall canonicalEntry)
  intro j hj
  rw [called]
  change (byteView ((execute (args part) s).mem.writeSize .q
    ((execute (args part) s).regs.rsp - 8#64) _)).cells _ = _
  rw [prep.memory,prep.stack,run.sp]
  simp only [byteView,Arm64.Memory.ofFn,push_preserves (g.push.offState j hj)]

theorem Round.state_kept (run : Round auth l base state work x sk i e s events t)
    (g : LoopGrant auth base state work) : StateKept (byteView s.mem) (byteView t.mem) state := by
  cases run with
  | @pair a b c d key value start test first second =>
    have inside := (List.getElem?_eq_some_iff.mp first.pos.iteration.present).choose
    have small : x.entries.length ≤ 16 := start.table.valid.1
    obtain ⟨stay,idx,_⟩ := gate_effect start.live start.atPC g.branchEnd start.table start.stateReg
      start.index (by omega)
    have current := start.keep stay test (idx.trans start.index)
    have stable := (locate_effect current.live current.atPC current.stateReg current.index (by omega)).1
    have kept := (advance_effect second.next.live second.next.atPC g.branchLoop second.next.index).1
    have fields := (first.state_kept g).trans (second.state_kept g)
    rw [stable.memory,stay.memory] at fields
    rw [kept.memory]
    exact fields

theorem Rounds.state_kept (run : Rounds auth l base state work x sk s i history t)
    (g : LoopGrant auth base state work) : StateKept (byteView s.mem) (byteView t.mem) state := by
  induction run with
  | zero => exact fun _ _ => rfl
  | succ prev it one ih => exact ih.trans (one.state_kept g)

end Discv5.RecordBuild.X86_64
