import ImportedProofs.Secp256k1Sign.DatagramScopeRISCV64
import ImportedProofs.Secp256k1Sign.DatagramTwinRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (Timeline ticks budget)
open Discv5.Reseed.RISCV64 (projectedMemory)
open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

variable {g : Decoder} {plan : Timeline g.layout g.ordinary} {ops : List instruction}
  {events : List PacketDecode.RISCV64.Observation} {v f : RegisterMachine} {u w : CPU}
  {a : Landing g r.link r.initial.pc (frameSP r.initial) b i (toDecoder r.link r.initial.pc u) v}


variable {place : Bucket.RISCV64.Placement} {msg : Delivery}

open Discv5.RecordBuild.RISCV64 (wrapperObservations)

variable {q : Ticket r p g place b i}

def contained (layout : TranslatedMemory) (es : List Access) :=
  ∀ a ∈ es, a.Within layout.observed

theorem contained_append {es fs} :
    contained layout (es ++ fs) ↔ contained layout es ∧ contained layout fs := by
  simp only [contained,List.mem_append,or_imp,forall_and]

def entryTrace (l : LinkLayout) (s t u : CPU) :=
  let (a,b,c,d,e,f,g,h) := frontEvents l s t u
  a ++ b ++ c ++ d ++ e ++ f ++ g ++ h

def dispatchTrace (l : LinkLayout) (t : CPU) :=
  let (a,b,c) := routeEvents l t
  a ++ b ++ c

def exitTrace (l : LinkLayout) (h : Handler) (t : CPU) :=
  (tailEvents l h t).1 ++ (tailEvents l h t).2

noncomputable def Through.localEvents (a : Through q) : List Access :=
  entryTrace r.link r.initial a.t a.u ++ dispatchTrace r.link a.cpu ++
    lastEvents r.link r.initial.pc i a.cpu

theorem FrontRun.inside (h : FrontRun r p b i m n o z v t u xs ys) :
    contained layout (entryTrace r.link r.initial t u) := by
  obtain ⟨_,entry,first⟩ := h.stage.begin.opened
  obtain ⟨_,_,family,clear,packet⟩ := h.stage.middle
  obtain ⟨_,staged,second⟩ := packet
  obtain ⟨_,decode,third⟩ := h.decode
  simp only [entryTrace,frontEvents,contained_append]
  refine ⟨⟨⟨⟨⟨⟨⟨ScheduledLocal.within entry,first.2⟩,ScheduledLocal.within family⟩,?_⟩,
    ScheduledLocal.within staged⟩,second.2⟩,ScheduledLocal.within decode⟩,third.2⟩
  split
  · rename_i eq
    rw [if_pos eq] at clear
    exact ScheduledLocal.within clear
  · simp [contained]

theorem Runtime.route_inside {tick} (h : r.routeRun tick m s n) :
    contained layout (dispatchTrace r.link s) := by
  obtain ⟨_,test,pick⟩ := h
  simp only [dispatchTrace,routeEvents,contained_append]
  by_cases ok : s.reg 10 = 0
  · rw [if_pos (show s.reg 10#5 = 0#64 from ok)] at pick
    obtain ⟨_,reset,next⟩ := pick
    rw [if_pos ok,if_pos ok]
    refine ⟨⟨ScheduledLocal.within test,ScheduledLocal.within reset⟩,?_⟩
    split
    · simp [contained]
    · rename_i miss
      rw [if_neg miss] at next
      exact ScheduledLocal.within next
  · rw [if_neg ok,if_neg ok]
    exact ⟨⟨ScheduledLocal.within test,by simp [contained]⟩,by simp [contained]⟩

theorem Runtime.exit_inside {h tick}
    (path : r.returnPath tick m s n h)
    (ret : r.localRun (r.exitTick tick h) n (rejoin h s) .exit o) :
    contained layout (exitTrace r.link h s) := by
  rw [exitTrace,contained_append]
  refine ⟨?_,ScheduledLocal.within ret⟩
  cases h with
  | handshake => simp [tailEvents,contained]
  | message => exact ScheduledLocal.within path
  | whoareyou => exact ScheduledLocal.within path

theorem Through.inside {tr out final} (a : Through q)
    (done : Completion r place b i a.tick a.f a.cpu tr out final) :
    contained layout a.localEvents := by
  obtain ⟨_,route⟩ := done.result.2.1
  rw [localEvents,contained_append,contained_append]
  refine ⟨⟨a.front.front.inside,Runtime.route_inside route⟩,?_⟩
  cases done with
  | drop path =>
    rw [lastEvents,nextBlock,path.bad]
    exact ScheduledLocal.within path.exit
  | handle arr _ _ _ =>
    rw [lastEvents,nextBlock,arr.selected]
    exact arr.call.2

end Discv5.OnDatagram.RISCV64
