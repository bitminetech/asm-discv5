import Proofs.Discv5ShellOpenX86_64MacOSDispatchPeer

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS


open Discv5.ShellReceive.X86_64.Linux (fetch ReadOutside WriteOutside)

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem Replay.peer {initial : Cpu} {a : Val} {trace} (entry : Entry g ep initial)
    (peer : Peer initial a) (b : BitVec 8)
    (run : Replay c flags initial.rip (continuation initial) initial.regs.rsp s trace log t)
    (safe : TraceWithin initial trace) :
    Replay c flags initial.rip (continuation initial) initial.regs.rsp
      (Discv5.ShellReceive.X86_64.Linux.patch s a b) trace log (Discv5.ShellReceive.X86_64.Linux.patch t a b) := by
  induction run with
  | done => exact .done _
  | @ordinary s t u tr effects i instr live running pc bytes decoded retired tail ih =>
    have front : (Observation.user (observe s instr)).Within initial := safe _ (.head _)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have code := patch_fetch_span b peer (parent_fetch_within entry pc (slot_bounds i))
    rw [bytes] at decoded
    obtain ⟨obs, stepEq⟩ := patch_user i s instr a b decoded live rd wr
    rw [← obs]
    refine .ordinary i instr live running pc (code.trans bytes) ?_ ?_ (ih (fun x h => safe x (.tail _ h)))
    · rwa [code, bytes]
    · rw [stepEq, retired]
  | @sockaddr s t u tr effects calls pc running link stack completed tail ih =>
    have helper : TraceWithin initial (calls.map .sockaddr) :=
      fun x h => safe x (List.mem_append.mpr (.inl h))
    refine .sockaddr pc running ?_ stack (sockaddr_run_patch b peer entry.sockaddrCodeValid completed helper)
      (ih (fun x h => safe x (List.mem_append.mpr (.inr h))))
    exact (patch_link entry peer b stack).trans link
  | @endpoint s t u tr effects calls pc running link stack completed tail ih =>
    have helper : TraceWithin initial (calls.map .endpoint) :=
      fun x h => safe x (List.mem_append.mpr (.inl h))
    refine .endpoint pc running ?_ stack (endpoint_run_patch b peer entry.endpointCodeValid completed helper)
      (ih (fun x h => safe x (List.mem_append.mpr (.inr h))))
    exact (patch_link entry peer b stack).trans link
  | @native s t u tr events effects op pc running dispatch live target stack tail ih =>
    have before : TraceWithin initial events := fun x h => safe x (List.mem_append.mpr (.inl h))
    have native : (Observation.native t.rip t.regs.rsp host.tls op (arguments t op)).Within initial :=
      safe _ (List.mem_append.mpr (.inr List.mem_cons_self))
    obtain ⟨_,_,read,_,tls,call⟩ := native
    have after := ih (fun _ h => safe _ (List.mem_append.mpr (.inr (.tail _ h))))
    rw [← patch_resume b c flags op peer call read tls] at after
    have next := Replay.native (s := Discv5.ShellReceive.X86_64.Linux.patch s a b)
      (t := Discv5.ShellReceive.X86_64.Linux.patch t a b) op pc running (dispatch.peer peer b before) live target stack after
    rw [patch_call b op peer call] at next
    exact next

theorem Finished.peer {a : Val} {trace} (entry : Entry g ep s) (away : Peer s a)
    (b : BitVec 8) (run : Finished c flags s t trace log) (safe : TraceWithin s trace) :
    Finished c flags (Discv5.ShellReceive.X86_64.Linux.patch s a b) (Discv5.ShellReceive.X86_64.Linux.patch t a b) trace log := by
  unfold Finished
  rw [peer_return entry away b]
  exact ⟨run.1.peer entry away b safe, run.2⟩

def Outside (a p : Val) (n : Nat) : Prop := ∀ i < n, a ≠ p + BitVec.ofNat 64 i

def CallOutside (a : Val) : Call → Prop
  | .errnoAddress | .socket .. | .close .. => True
  | .setOption _ _ _ ptr _ _ => Outside a ptr 4
  | .bind _ ptr len _ => Outside a ptr len.toNat
  | .name _ ptr len _ => Outside a ptr 128 ∧ Outside a len 4

def RaceFree (a : Val) : Observation → Prop
  | .loader access | .user access | .sockaddr access | .endpoint access =>
    Outside a access.pc access.width ∧ ReadOutside a access ∧ WriteOutside a access
  | .resolve _ stack slot _ _ => Outside a stack 16 ∧ Outside a slot 8
  | .native _ stack tls _ call => Outside a stack 8 ∧ Outside a tls 4 ∧ CallOutside a call

theorem eventApart {a : Val} {obs : Observation} (peer : Peer s a)
    (safe : obs.Within s) : RaceFree a obs := by
  have code {pc n} (h : FetchWithin s pc n) : Outside a pc n :=
    fun i fit same => peer.1 (same ▸ h i fit)
  cases obs with
  | user | loader | sockaddr | endpoint => exact ⟨code safe.1, safe.2.peer peer⟩
  | resolve => exact ⟨peer_input peer safe.2.2.1,peer_output peer safe.2.2.2.1⟩
  | native _ _ _ _ call =>
    obtain ⟨_,_,read,_,tls,allowed⟩ := safe
    refine ⟨peer_input peer read,peer_output peer tls,?_⟩
    cases call with
    | errnoAddress | socket | close => trivial
    | setOption | bind => exact peer_input peer allowed
    | name => exact ⟨peer_output peer allowed.1, peer_input peer allowed.2.1⟩

end Discv5.ShellOpen.X86_64.MacOS
