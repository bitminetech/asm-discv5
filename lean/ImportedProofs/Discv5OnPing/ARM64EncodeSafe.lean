import ImportedProofs.Discv5OnPing.ARM64IdSafe

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : State}
variable {e : Trace} {a : Answer}

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

def AddressSafe (l : Layout) (code : Address → Prop) (ev : RLPBytes.ARM64.Access) :=
  (∀ n < 4, code (ev.pc + BitVec.ofNat 64 n)) ∧
  (∀ q, ev.read = some q → privateByte l q) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_seq (h : Interface r d c initial) (path : Route r c initial y a u w k m z) :
    ∀ ev ∈ a.sequence, RLPUInt.ARM64.Granted (sequenceCall initial.pc l.state r.sequence u) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.seqStep path.seqAt).2.2.2.1
  have mapping := h.seqMap _ path.seqAt
  intro ev listed
  have ok := (links.scalar.memorySafety (sequenceCall initial.pc l.state r.sequence u) w a.sequence
    path.seqEntry path.seqCall).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_seq r)).inside.2 _ hit)

theorem safe_ip (h : Interface r d c initial) (path : Route r c initial y a u w k m z) :
    ∀ ev ∈ a.ip, RLPBytes.ARM64.Granted (bytesCall initial.pc r.family w) ev ∧ AddressSafe l code ev := by
  have o := h.front.origin
  have args := (h.ipStep path.ipAt).2.2.2.1
  have mapping := h.ipMap _ path.ipAt
  intro ev listed
  have ok := (links.bytes.memorySafety (bytesCall initial.pc r.family w) k a.ip
    path.ipEntry path.ipCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)
  · intro q eq
    have hit := (ok.2.2.1 q eq).1
    rw [args.input] at hit
    exact private_scratch ((address_inside o.space.inner.valid r).2 _ hit)
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_ip r)).inside.2 _ hit)

theorem safe_port (h : Interface r d c initial) (path : Route r c initial y a u w k m z) :
    ∀ ev ∈ a.port, RLPUInt.ARM64.Granted (portCall initial.pc r.portWord k) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.portStep path.portAt).2.2.2.1
  have mapping := h.portMap _ path.portAt
  intro ev listed
  have ok := (links.scalar.memorySafety (portCall initial.pc r.portWord k) m a.port
    path.portEntry path.portCall).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_port r)).inside.2 _ hit)

end Discv5.OnPing.ARM64
