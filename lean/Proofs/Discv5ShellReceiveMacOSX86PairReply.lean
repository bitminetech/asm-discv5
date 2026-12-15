import Proofs.Discv5ShellReceiveMacOSX86PairSetup

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


structure PairOutput (r : PairPollResult due origin) where
  value : Val
  low : r.result.map (fun v => v.truncate 32) = some (value.truncate 32)

def reported (s : Cpu) (m : Mem) (socket queue : BitVec 16) :=
  writePairPoll m (sp s+152) socket queue

def pairMemory (s : Cpu) (p : ProcessView) (m : Mem) : PairPollResult due origin → Mem
  | .error err _ => setErrno p m err
  | .socket x y _ => reported s m x y
  | .elapsed .. => reported s m 0 1
  | .unreliableQueue flags .. => reported s m 0 flags
  | .pending | .canceled => m

def pairReply (s : Cpu) (p : ProcessView) (m : Mem) (out : PairOutput poll) : Return :=
  ⟨out.value,pairMemory s p (pushed s 383 m) poll⟩

theorem pair_model (s : Cpu) (p : ProcessView) (m : Mem) (out : PairOutput poll) :
    ∃ canonical, pairPollReturn p (pushed s 383 m) (sp s+152) poll = some canonical ∧
      (pairReply s p m out).memory = canonical.memory ∧
      (pairReply s p m out).value.truncate 32 = canonical.value.truncate 32 := by
  have word := out.low
  cases poll with
  | pending | canceled => cases word
  | error | socket | elapsed | unreliableQueue => exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩

theorem reported_flags (s : Cpu) (m : Mem) (x y : BitVec 16) :
    (reported s m x y).readSize .w (sp s+158) = x.zeroExtend 64 ∧
    (reported s m x y).readSize .w (sp s+166) = y.zeroExtend 64 := by
  have pair := pair_poll_written_words m (sp s+152) x y
  rw [BitVec.add_assoc (sp s) 152 6,BitVec.add_assoc (sp s) 152 14] at pair
  exact pair

theorem pair_post (a : Layout s process) (held : Held s process old q 0 m)
    (poll : PairPollResult due origin) :
    Preserves s process m (pairMemory s process (pushed s 383 m) poll) ∧
      Held s process old q 0 (pairMemory s process (pushed s 383 m) poll) := by
  have d := (Delta.refl _ _ m).push a 383
  have report (x y : BitVec 16) :
      Preserves s process m (reported s (pushed s 383 m) x y) ∧
        Held s process old q 0 (reported s (pushed s 383 m) x y) := by
    have e := d.store a 158 .w (x.zeroExtend 64) (by decide)
    have keep := (held.keep e.queue).gap a 166 .w (y.zeroExtend 64) (by decide) (by decide)
    rw [reported,writePairPoll,BitVec.add_assoc,BitVec.add_assoc]
    exact ⟨e.outside.localWrite 166 .w (y.zeroExtend 64) (by decide),keep⟩
  cases poll with
  | pending | canceled => exact ⟨d.outside,held.keep d.queue⟩
  | error err _ => exact ⟨(d.errno a err).outside,held.keep (d.errno a err).queue⟩
  | socket x y _ => exact report x y
  | elapsed => exact report 0 1
  | unreliableQueue y _ _ => exact report 0 y

def PairSetup (s u : Cpu) (q : Queue) (tr : List Access) (w : Cpu) :=
  Segment s.rip (continuation s) u tr w ∧ PairInput s q (pushed s 383 w.mem)

theorem pair_setup (a : Layout s process) (h : At s exports u 334) (held : Held s process old q 0 u.mem) :
    ∃ tr w, PairSetup s u q tr w ∧ tr.length = 7 ∧ At s exports w 383 ∧
      Held s process old q 0 w.mem ∧ w.mem = pairRecord s u.mem ∧
      w.regs.r13 = u.regs.r13 ∧ w.regs.r14 = u.regs.r14 ∧ stackRequest .poll w = pairArgs s := by
  obtain ⟨pre,v,k,run,point,mem,e,f⟩ := pair_store a h held
  obtain ⟨body,w,n,path,post,same,e',f',arg⟩ := pair_arguments a point
  have write := same.trans mem
  obtain ⟨_,keep,input⟩ := pair_frame a held
  refine ⟨_,w,⟨run.append path,?_⟩,by simp [k,n],post,?_,write,e'.trans e,f'.trans f,arg⟩
  · rw [write]; exact input.push 383
  · rw [write]; exact keep

end Timer

end Discv5.ShellReceive.MacOS.X86_64
