import ImportedProofs.Discv5SendMessage.RISCV64Stream

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

def Reach (c : Context p l i code) (initial s : Machine) : Prop :=
  ∃ blocks events, Chain (Step c) blocks initial events s

structure Arrived (c : Context p l i code) (initial s : Machine) : Prop where
  reach : Reach c initial s
  resident : Resident p c.base l code initial s

structure Origin (c : Context p l i code) (initial : Machine) : Prop where
  stop : c.stop = (link initial)
  entry : SaveEntry p initial c.base
  v : l.Valid i
  a : l.isa = .riscv64
  sp : l.sp = stackPointer initial
  sep : CodeSeparate l code
  input : Inputs (ramView p initial) l i
  work : initial.regs.get? .x10 = some l.scratch.base
  peer : initial.regs.get? .x11 = some l.target.base
  ep : initial.regs.get? .x12 = some l.endpoint.base
  distinct : ∀ u b, (scope l code).protected u → (stack initial).Contains b →
      p.physical u = p.physical b → u = b
  map : Mapping p (scope l code).protected (l.header.base+32)
  access : let u := pushState p initial c.base 13
      ∀ t, Kept u t → t.mem = u.mem → Ready p t c.base (link initial) ∧ WordRead p t (l.scratch.base+8)
  store : let u := contextState (pushState p initial c.base 13) c.base l.scratch.base l.target.base l.endpoint.base l.state
      ∀ t, Kept u t → t.mem = u.mem → Ready p t c.base (link initial) ∧
        OrdinaryWordWrite t (l.header.base+32) (p.physical (l.header.base+32))
  image : ∀ q, (callerCode c.base).Contains q → code q
  unique : UniqueData p l code
  align : ∀ child, Sail.BitVec.access (childPC c.base child) 0 = 0#1
  even : ∀ n, (sitePC c.base n).toNat % 2 = 0
  profile : ∀ s, Reach c initial s → ∀ t, Kept s t → t.mem = s.mem →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode c.base) a width →
      OrdinaryRead (view p t) t a width (.InstructionFetch ())
  udp : i.destination.wellFormed

variable {c : Context p l i code} {initial t : Machine}

theorem Reach.extend {bs es} (h : Reach c initial s) (path : Chain (Step c) bs s es t) :
    Reach c initial t := by
  obtain ⟨_,_,run⟩ := h
  exact ⟨_,_,run.append path⟩

theorem Origin.body (o : Origin c initial) {n : Nat} {xs : List Access}
    (run : BodyReplay c.base (link initial) s xs t) (len : xs.length = n) :
    Step c (.body n) s (.body xs) t := by
  apply Step.body _ len
  rw [o.stop]
  exact run

theorem Arrived.region (h : Arrived c initial s) (o : Origin c initial) :
    ∀ t, Kept s t → t.mem = s.mem → Ready p t c.base (link initial) := by
  intro t kept eq
  obtain ⟨compressed,landing,fetch⟩ := o.profile s h.reach t kept eq
  refine ⟨o.entry.callerValid,o.entry.alignment,o.entry.outside,?_,compressed,landing,fetch⟩
  intro k hk
  have same := h.resident.loaded o.entry o.image k hk
  change (t.mem[(p.physical (c.base + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
  rw [eq]
  exact same

theorem begin_run (o : Origin c initial) :
    let t := (firstState p c.base initial l)
    Step c (.body 20) initial (.body (firstTrace c.base initial l.scratch.base)) t ∧
      Arrived c initial t ∧ t.regs.get? .PC = some (sitePC c.base 20) ∧ Live t l ∧
      Opening l i code (ramView p initial) (ramView p (pushState p initial c.base 13)) (ramView p t) := by
  obtain ⟨run,cur,live,opened⟩ := opening o.entry o.v o.a o.sp o.sep o.input o.work o.peer o.ep
    o.distinct o.map o.access o.store
  have step := o.body (n := 20) run rfl
  exact ⟨step,⟨⟨_,_,Chain.single step⟩,firstState_platform p c.base initial l,opened.kept,firstState_ambient p c.base initial l⟩,cur,live,opened⟩

end Discv5.SendMessage.RISCV64
