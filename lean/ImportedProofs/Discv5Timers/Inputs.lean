import ImportedProofs.Discv5Timers.Launch

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}

/-- The decoded fields of the request are needed only along the
    paths which read them. In particular, a vacant slot has no deadline
    or response-count constraint. -/
structure RequestView (l : Layout) (i : Input) (m : Memory) (j : Nat) : Prop where
  marker : m.read8 (request l j+124) = (i.request j).marker
  deadline : (i.request j).marker ≠ 0 → m.read64 (request l j+128) = (i.request j).deadline
  received : (i.request j).expired i.now → m.read8 (request l j+137) = (i.request j).received

theorem RequestView.test (h : RequestView l i m j) :
    (requestAt l m j).expired i.now ↔ (i.request j).expired i.now := by
  simp only [requestAt,Request.expired,h.marker]
  exact ⟨fun g => ⟨g.1,by rw [← h.deadline g.1]; exact g.2⟩,
    fun g => ⟨g.1,by rw [h.deadline g.1]; exact g.2⟩⟩

theorem RequestView.answer (h : RequestView l i m j) (active : (i.request j).expired i.now) :
    (requestAt l m j).answered = (i.request j).answered := by
  simp only [requestAt,Request.answered,h.received active]

structure PeerView (l : Layout) (i : Input) (m : Memory) : Prop where
  marker : ∀ j < NodeFind.slotCount, m.read8 (node l j+104) = (i.peer j).marker
  flag : ∀ j < NodeFind.slotCount, (i.peer j).marker = 1 →
    m.read8 (node l j+108) = (i.peer j).pending
  check : ∀ j < NodeFind.slotCount, (i.peer j).marker = 1 → (i.peer j).pending = 0 →
    m.read64 (node l j+128) = (i.peer j).check

theorem PeerView.test (h : PeerView l i m) (small : j < NodeFind.slotCount) :
    (peerAt l m j).due i.now ↔ (i.peer j).due i.now := by
  simp only [peerAt,Peer.due,h.marker j small]
  constructor
  · rintro ⟨live,idle,time⟩
    rw [h.flag j small live] at idle
    rw [h.check j small live idle] at time
    exact ⟨live,idle,time⟩
  · rintro ⟨live,idle,time⟩
    rw [h.flag j small live,h.check j small live idle]
    exact ⟨live,idle,time⟩

theorem PeerView.first (h : PeerView l i m) (hit : oldest i NodeFind.slotCount = some j) :
    j < NodeFind.slotCount ∧ (peerAt l m j).due i.now ∧
    ∀ k, k < NodeFind.slotCount → (peerAt l m k).due i.now →
      (peerAt l m j).check.toNat ≤ (peerAt l m k).check.toNat ∧
      ((peerAt l m j).check = (peerAt l m k).check → j ≤ k) := by
  obtain ⟨small,ready,first⟩ := selected_first hit
  refine ⟨small,(h.test small).mpr ready,?_⟩
  intro k bound ok
  have due := (h.test bound).mp ok
  simp only [peerAt,h.check j small ready.1 ready.2.1,h.check k bound due.1 due.2.1]
  exact first k bound due

/-- The peer and transport descriptors correspond to the live state at
    each call. They are distinct because earlier calls may allocate,
    retire, or send further requests before the next slot is reached. -/
structure Calls where
  retire : Fin 32 → SendMessage.Input
  index : Fin 32 → Fin 4
  answer : Fin 32 → Row
  ping : SendMessage.Input
  refresh : SendMessage.Input
  seed : Seed
  next : Fin 4 → SendMessage.Input
  row : Fin 4 → Row

def Calls.endingAt (b : Calls) (l : Layout) (m : Memory) (r : Fin 32) :=
  ending l m (b.retire r) r (b.index r) (b.answer r)

def Calls.seedAt (b : Calls) (l : Layout) (m : Memory) :=
  seedInput l m b.refresh b.seed

def Calls.advanceAt (b : Calls) (l : Layout) (m : Memory) (k : Fin 4) :=
  advanceInput l m (b.next k) k (b.row k)

structure Transport (l : Layout) (code : Word → Prop) (m : Memory) (now : Word)
    (d : SendMessage.Input) : Prop where
  space : Space l d code
  core : Core m l d
  clock : d.now = now

structure Retirement (l : Layout) (code : Word → Prop) (b : Calls) (i : Input)
    (m : Memory) (r : Fin 32) : Prop where
  transport : Transport l (reserve l code) m i.now (b.retire r)
  observed : RequestView l i m r.val
  index : LinkedRow l m r (b.index r) (b.answer r)

structure Ping (l : Layout) (code : Word → Prop) (b : Calls) (i : Input)
    (allocated : Bool) (m : Memory) (j : Nat) : Prop where
  transport : Transport (pingLayout l) (borrow l code) m i.now b.ping
  peer : Node m (node l j) b.ping
  vacancy : allocated = false ↔ vacancies l m none = []

structure Refresh (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (m : Memory) : Prop where
  transport : Transport l (reserve l code) m i.now b.refresh
  table : SeedAt l m b.seed

structure Advance (l : Layout) (code : Word → Prop) (b : Calls) (i : Input)
    (m : Memory) (k : Fin 4) : Prop where
  transport : Transport (advanceLayout l) (LookupAdvance.loan (advanceLayout l) (borrow l code))
    m i.now (b.next k)
  live : m.read64 ((lookupArea l k).base+32) ≠ 0 → RowAt (advanceLayout l) m k (b.row k)

variable {b : Calls} {a : Bool}

theorem Retirement.dispatch (h : Retirement l code b i m r)
    (active : (i.request r.val).expired i.now) :
    let e := b.endingAt l m r
    e.request = request l r.val ∧ e.success = (i.request r.val).answered ∧
    e.now = i.now ∧ RequestEnd.Before l e (b.answer r).book (b.retire r) (borrow l code) r m :=
  ⟨rfl,h.observed.answer active,h.transport.clock,
    retirement_ready h.transport.core h.transport.space h.index⟩

theorem Ping.dispatch (h : Ping l code b i a m j)
    (hit : oldest i NodeFind.slotCount = some j) :
    RequestStart.EntryData (pingLayout l) (pingArgs l j) b.ping (borrow l code) m ∧
    ((pingResult l b.ping m j).address = 0 ↔ a = false) :=
  ⟨ping_ready h.transport.space h.transport.core h.peer hit,
    (exhausted h.transport.space.valid j).trans h.vacancy.symm⟩

theorem Refresh.dispatch (h : Refresh l code b i m) :
    LookupStart.Source l (l.state+72) (borrow l code) ∧
    LookupStart.Before l (b.seedAt l m) b.seed.directory b.refresh (borrow l code) (l.state+72) m :=
  refresh_ready h.transport.space h.transport.core h.table

theorem Advance.dispatch (h : Advance l code b i m k) :
    let z := b.advanceAt l m k
    z.lookup = k ∧ z.Valid ∧
    StateAt (advanceLayout l) (b.next k) (LookupAdvance.loan (advanceLayout l) (borrow l code)) z.free m ∧
    m.read64 ((lookupArea (advanceLayout l) z.lookup).base+32) = z.active ∧
    (z.active ≠ 0 → Remaining (advanceLayout l) z (b.row k).book 0 m) ∧
    (b.next k).capacity = z.capacity ∧ (b.next k).used = z.used :=
  ⟨rfl,advance_ready h.transport.space h.transport.core h.live⟩

end Discv5.Timers
