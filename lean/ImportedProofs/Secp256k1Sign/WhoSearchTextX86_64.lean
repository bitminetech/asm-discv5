import ImportedProofs.Secp256k1Sign.WhoTextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_outside frame_saved_memory)

def searchVisits (l : LinkLayout) (s : Cpu) (i : Input) (t : Cpu) : Visits :=
  callVisits l .findRequest s ++ [(.test .found,t)] ++
  if (find i).isSome then [(.test .pending,execute (block l (.test .found)) t)] else []

theorem Arrived.loaded (x : Arrived a l s i t xs) (o : Opening a l s i) (h : TextLoans W l s i) :
    Loaded W s (searchVisits l s i t) ∧ Retains W s (dispatch l i t) := by
  have saved (q : Address) (hit : W q) :
      (pushedMemory s 6).read q = s.mem.read q := by
    rw [← frame_saved_memory .entry]
    exact frame_saved_outside .entry s _ (h.separate q hit).save
  have first : Loaded W s (callVisits l .findRequest s) := by
    have step := open_frame s o.start.live
    refine enter_loaded ?_ (.refl _) step.pc ?_
    · change s.rip = s.rip + 0#64
      rw [BitVec.add_zero]
    · rw [open_decoded]
      intro q hit
      rw [step.memory]
      exact saved q hit
  have lookup : Retains W s (toLookup l s) := by
    obtain ⟨_,_,_,_,_,_,mem,_⟩ := entry_shape l s o.start.live o.start.targetOK
    intro q hit
    rw [mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    · exact saved q hit
    · exact (h.separate q hit).link
  have found := lookup.next (u := t) (fun q hit => x.run.safe.2 q (h.lookup q hit))
  have pc : t.rip = s.rip + 29 := x.run.abi.1.trans x.run.loan.back
  refine ⟨(first.append (Loaded.single (b := .test .found) pc found)).append ?_,found.via x.check.mem⟩
  cases f : find i with
  | none => simp [Loaded]
  | some k =>
    obtain ⟨ip,_,_,same,_⟩ := x.run.test l s.rip o.exitOK
    rw [if_neg (pointer_active f o.valid.state.1)] at ip
    exact Loaded.single (b := .test .pending) ip (found.via same)

end Discv5.OnWhoareyou.X86_64
