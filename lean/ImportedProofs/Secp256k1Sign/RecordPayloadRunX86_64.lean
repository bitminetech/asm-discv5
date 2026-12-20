import ImportedProofs.Secp256k1Sign.RecordSavedSignX86_64
import ImportedProofs.Secp256k1Sign.RecordPublicX86_64
import ImportedProofs.Secp256k1Sign.RecordLinkX86_64

namespace Discv5.RecordBuild.X86_64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : LinkLayout} {s : Cpu} {x : Input} {sk : Vector UInt8 32}

inductive PayloadRun (a : RLPUInt.X86_64.Authority) (auth : RLPBytes.X86_64.Authority) (l : LinkLayout)
    (x : Input) (sk : Vector UInt8 32) (s : Cpu) :
    Cpu → List RLPUInt.X86_64.Access → List RoundEvents → Prop where
  | build {t events history u}
      (start : Started l x sk s)
      (entry : RLPUInt.X86_64.Entry a (sequenceCall l s))
      (run : EncodedSequence a x (sequenceCall l s) t events)
      (path : Rounds auth l s.rip (statePtr s) (workPtr s) x sk (step initIndex t) x.entries.length history u)
      (head : Head s.rip (statePtr s) (workPtr s) x sk x.entries.length (s.rip + 95) (payload x) (execute gate u))
      (touched : LocalWrite (workPtr s) true (byteView (sequenceCall l s).mem) (byteView (execute payloadGuard (execute gate u)).mem))
      (result : Measured s.rip (statePtr s) (workPtr s) x sk s (execute payloadGuard (execute gate u)))
      (saved : Saved s (execute payloadGuard (execute gate u))) :
      PayloadRun a auth l x sk s (execute payloadGuard (execute gate u)) events history

theorem Started.run_payload {a : RLPUInt.X86_64.Authority} {auth : RLPBytes.X86_64.Authority}
    (h : Started l x sk s) (g : SeedGrant a s.rip (statePtr s) (workPtr s) (sequenceCall l s))
    (grant : LoopGrant auth s.rip (statePtr s) (workPtr s)) (target : canonical (s.rip + 327) = true) :
    ∃ out trace history, PayloadRun a auth l x sk s out trace history := by
  obtain ⟨t,events,history,u,done,rounds,last,touched,result⟩ := h.payload g grant target
  have entry := g.entry h.reached.dst (by rw [h.reached.stack,workPtr];bv_omega)
  exact ⟨_,events,history,.build h entry done rounds last touched result
    (h.saved.local_write touched)⟩

theorem PayloadRun.public {a auth b other sk' s' u u' xs ys history history'}
    (one : PayloadRun a auth l x sk s u xs history)
    (two : PayloadRun b other l x sk' s' u' ys history')
    (base : s.rip = s'.rip) (ptr : statePtr s = statePtr s') (sp : s.regs.rsp = s'.regs.rsp) :
    xs = ys ∧ history = history' := by
  have work : workPtr s = workPtr s' := by rw [workPtr,workPtr,sp]
  cases one with
  | build start entry run rounds _ _ _ _ =>
    cases two with
    | build start' entry' run' rounds' _ _ _ _ =>
      constructor
      · apply sequence_trace entry entry' _ run run'
        apply start.reached.same start'.reached base sp
        have eq := (start.reached.seq.symm.trans start.seq).trans (start'.reached.seq.symm.trans start'.seq).symm
        exact eq
      · rw [base,ptr,work] at rounds
        exact rounds.public rounds'

variable {a : RLPUInt.X86_64.Authority} {auth : RLPBytes.X86_64.Authority}
  {u : Cpu} {trace : List RLPUInt.X86_64.Access} {history : List RoundEvents}

theorem PayloadRun.outcome (run : PayloadRun a auth l x sk s u trace history) :
    Measured s.rip (statePtr s) (workPtr s) x sk s u ∧ Saved s u ∧
    LocalWrite (workPtr s) true (byteView (sequenceCall l s).mem) (byteView u.mem) := by
  cases run with
  | build _ _ _ _ _ touched result saved => exact ⟨result,saved,touched⟩

theorem PayloadRun.reject (run : PayloadRun a auth l x sk s u trace history) (tooBig : 233 < (payload x).length) :
    ExitPoint s.rip (statePtr s) (workPtr s) x sk (byteView s.mem) u ∧ Saved s u :=
  ⟨ExitPoint.too_long run.outcome.1 tooBig,run.outcome.2.1⟩

end Discv5.RecordBuild.X86_64
