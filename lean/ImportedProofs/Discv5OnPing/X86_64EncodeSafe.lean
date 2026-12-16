import ImportedProofs.Discv5OnPing.X86_64IdSafe

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Covers)
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : Cpu}
variable {e : Trace} {a : Answer}

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.X86_64.Access) :=
  (∀ n < ev.width, code (ev.ip + BitVec.ofNat 64 n)) ∧
  (∀ q, ev.read = some q → ∀ j < 8, privateByte l (q + BitVec.ofNat 64 j)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

def AddressSafe (l : Layout) (code : Address → Prop) (ev : RLPBytes.X86_64.Access) :=
  (∀ n < ev.width, code (ev.ip + BitVec.ofNat 64 n)) ∧
  Covers (privateByte l) ev.read ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_seq (h : Interface auth r d c initial) (path : Route auth r c initial y a u w k m z) :
    ∀ ev ∈ a.sequence, RLPUInt.X86_64.Granted (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence u) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.seqStep path.seqAt).2.2.2.1
  have mapping := h.seqMap _ path.seqAt
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence u) w a.sequence
    path.seqEntry path.seqCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  · intro q eq j hj
    have hit := ((ok.2.2.1 q eq).2 j hj).1
    rw [RLPUInt.X86_64.returnSlot,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_seq r)).inside.2 _ hit)

theorem safe_ip (h : Interface auth r d c initial) (path : Route auth r c initial y a u w k m z) :
    ∀ ev ∈ a.ip, RLPBytes.X86_64.Granted (bytesAuthority auth) (bytesCall initial.rip r.family w) ev ∧ AddressSafe l code ev := by
  have o := h.front.origin
  have args := (h.ipStep path.ipAt).2.2.2.1
  have mapping := h.ipMap _ path.ipAt
  intro ev listed
  have ok := (links.bytes.memorySafety (bytesAuthority auth) (bytesCall initial.rip r.family w) k a.ip
    path.ipEntry path.ipCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  · intro q width eq j hj
    rcases (ok.2.2.1 q width eq j hj).1 with hit|hit
    · rw [args.input] at hit
      exact private_scratch ((address_inside o.space.inner.valid r).2 _ hit)
    · rw [RLPBytes.X86_64.returnSlot,args.sp] at hit
      exact private_stack (.inl (return_in o.space o.arch hit))
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_ip r)).inside.2 _ hit)

theorem safe_port (h : Interface auth r d c initial) (path : Route auth r c initial y a u w k m z) :
    ∀ ev ∈ a.port, RLPUInt.X86_64.Granted (scalarAuthority auth) (portCall initial.rip r.portWord k) ev ∧ WordSafe l code ev := by
  have o := h.front.origin
  have args := (h.portStep path.portAt).2.2.2.1
  have mapping := h.portMap _ path.portAt
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarAuthority auth) (portCall initial.rip r.portWord k) m a.port
    path.portEntry path.portCall).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  · intro q eq j hj
    have hit := ((ok.2.2.1 q eq).2 j hj).1
    rw [RLPUInt.X86_64.returnSlot,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_port r)).inside.2 _ hit)

end Discv5.OnPing.X86_64
