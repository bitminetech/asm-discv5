import ImportedProofs.Discv5OnPing.RISCV64IdSafe

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y u w k m z v : Machine}
variable {e : Trace} {a : Answer}

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

def AddressSafe (l : Layout) (code : Address → Prop) (ev : RLPBytes.RISCV64.Access) :=
  (∀ g ∈ ev.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)) ∧
  (∀ q, ev.read = some q → privateByte l q) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_seq (h : Interface base r d c initial) (path : Route base r c initial y a u w k m z) :
    ∀ ev ∈ a.sequence, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (sequenceCall base l.state r.sequence u) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.seqStep path.seqAt).2.2.2.1
  have mapping := h.seqMap _ path.seqAt
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarLayout p) (sequenceCall base l.state r.sequence u) (childPC base .scalar) w a.sequence
    path.seqEntry path.seqCall).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_seq r)).inside.2 _ hit)

theorem safe_ip (h : Interface base r d c initial) (path : Route base r c initial y a u w k m z) :
    ∀ ev ∈ a.ip, RLPBytes.RISCV64.Granted (ReqidOut.RISCV64.layout p) (childPC base .bytes) (bytesCall base (sender l) r.family w) ev ∧ AddressSafe l code ev := by
  have o := h.front.origin
  have args := (h.ipStep path.ipAt).2.2.2.1
  have mapping := h.ipMap _ path.ipAt
  intro ev listed
  have ok := (links.bytes.memorySafety (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family w) (childPC base .bytes) k a.ip
    path.ipEntry path.ipCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)
  · intro q eq
    have hit := (ok.2.2.1 q eq).1
    rw [args.input] at hit
    exact private_scratch ((address_inside o.space.inner.valid r).2 _ hit)
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_ip r)).inside.2 _ hit)

theorem safe_port (h : Interface base r d c initial) (path : Route base r c initial y a u w k m z) :
    ∀ ev ∈ a.port, RLPUInt.RISCV64.Granted (scalarLayout p) (childPC base .scalar) (portCall base r.portWord k) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.portStep path.portAt).2.2.2.1
  have mapping := h.portMap _ path.portAt
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarLayout p) (portCall base r.portWord k) (childPC base .scalar) m a.port
    path.portEntry path.portCall).1 ev listed
  refine ⟨ok,?_,?_⟩
  · exact fun f hf n hn => mapping.text _ ((ok.2.1 f hf).1 n hn)

  · intro q byte eq
    have hit := (ok.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_port r)).inside.2 _ hit)

end Discv5.OnPing.RISCV64
