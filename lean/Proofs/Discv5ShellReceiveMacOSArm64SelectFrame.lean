import Proofs.Discv5ShellReceiveMacOSArm64SelectedIdle

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}

def heapWrites (s : State) (process : ProcessView) (p : Address) (x y : BitVec 32) (a : Address) :=
  mutableByte s process a ∨ Within p (bitmapBytes x y) a

theorem close_local {a : Address}
    (h : closeWrites (context s exports process) (savedBase s) a) : mutableByte s process a := by
  rcases h with ⟨j,hj,rfl⟩ | err
  · refine .inr (.inl ⟨48+j,by omega,?_⟩)
    have offset : savedBase s - 16 = stackBase s + BitVec.ofNat 64 48 := by
      unfold stackBase
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
    rw [offset,BitVec.ofNat_add,BitVec.add_assoc]
  · exact .inr (.inr (.inl err))

theorem heap_local {a : Address} (h : setWrites (context s exports process) p x y a) :
    heapWrites s process p x y a := by
  rcases h with heap | ⟨i,hi,rfl⟩ | err
  · exact .inr heap
  · exact .inl (.inl ⟨264+i,by omega,by rw [BitVec.ofNat_add]; exact BitVec.add_assoc ..⟩)
  · exact .inl (.inr (.inr (.inl err)))

theorem ThroughSelect.perms
    (run : ThroughSelect s api exports process req p f completion out tr t)
    (e : SelectLoans s api exports process req table q p) : HeadPerm s t process := by
  obtain ⟨_,_,v,_,poll,_,before,after⟩ := run
  have raw := poll.raw e.layout
  intro i hi
  refine (same_raw (after.delta.cells _ ?_)).trans (raw i hi)
  intro hit
  rcases heap_local hit with localHit | setHit
  · exact e.layout.away i hi localHit
  · exact e.allocation.head _ ⟨i,hi,rfl⟩ setHit

theorem ThroughSelect.released
    (run : ThroughSelect s api exports process req p f completion out tr t)
    (e : SelectLoans s api exports process req table q p)
    (space : HeapSpace (context s exports process) t.mem f.old q p)
    (changes : Changes (closeWrites (context s exports process) (savedBase s))
      (unlinked (context s exports process) t.mem) u.mem) :
    Changes (heapWrites s process p (readFD req) (timerFD q)) s.mem u.mem := by
  have raw := run.perms e
  obtain ⟨_,_,v,_,_,_,before,after⟩ := run
  let c := context s exports process
  let allowed := heapWrites s process p (readFD req) (timerFD q)
  let temp := fun a => allowed a ∨ Within (process.thread+8) 8 a
  have start : Changes temp s.mem v.mem :=
    weaken before.effect (fun _ h => h.elim (fun w => .inl (.inl w)) Or.inr)
  have current : Changes temp s.mem t.mem :=
    start.trans (weaken after.delta (fun _ h => .inl (heap_local h)))
  have unlink := current.trans (weaken (unlink_effect c _) (fun _ => Or.inr))
  have effect : Changes temp s.mem u.mem :=
    unlink.trans (weaken changes (fun _ h => .inl (.inl (close_local h))))
  have head (i : Nat) (hi : i < 8) :=
    changes.cells (process.thread+8+BitVec.ofNat 64 i) (fun h => e.layout.away i hi (close_local h))
  have restored : u.mem.read64 (process.thread+8) = q.previousHandler.toBitVec :=
    (same_word head).trans space.unlink.2.2
  refine ⟨?_,effect.readable,effect.perms⟩
  intro a outside
  by_cases inHead : Within (process.thread+8) 8 a
  · obtain ⟨i,hi,rfl⟩ := inHead
    have read := canRead_slice _ _ i 1 8 (by omega) e.layout.area.readable
    refine equal_cells read (effect.readable _ _ read) ?_ ?_
    · refine (same_raw (head i hi)).trans ?_
      exact (raw_quad (current.readable _ _ read) _ _).trans (raw i hi)
    · rw [← link_byte _ _ _ hi,← link_byte s.mem _ _ hi,restored,e.layout.previous]
  · exact effect.cells a (fun h => h.elim outside inHead)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
