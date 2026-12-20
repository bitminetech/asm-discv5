import ImportedProofs.Secp256k1Sign.RecordEnvelope

namespace Discv5.RecordBuild.Envelope
open Discv5.Baseline (Address Region)
open Arm64 (Memory)

set_option maxHeartbeats 1400000

def bodyEdge : Envelope → Edge
  | .content => .contentCopy
  | .record => .payload

def front (kind : Envelope) (n : Nat) (sig : Bytes) :=
  match kind with
  | .content => kind.bytes n
  | .record => kind.bytes n ++ RLPBytes.reference sig

def start (kind : Envelope) (n : Nat) :=
  kind.offset + (kind.bytes n).length + (kind.amount n - n)

def cursor (kind : Envelope) (work : Address) (n : Nat) := work + BitVec.ofNat 64 (kind.start n)

def encoded (kind : Envelope) (x : Input) (sig : Bytes) :=
  match kind with
  | .content => RecordBuild.content x
  | .record => signed x sig

variable {state work : Address} {x : Input} {n : Nat} {sig : Bytes} {m : Memory}

theorem split (kind : Envelope) (size : kind = .record → sig.length = 64) :
    kind.encoded x sig = kind.front (payload x).length sig ++ payload x ∧
    kind.start (payload x).length = kind.offset + (kind.front (payload x).length sig).length := by
  cases kind
  · simp [encoded,front,bytes,amount,start,RecordBuild.content,wrap,header]
  have len := signature_size sig (size rfl)
  simp only [encoded,front,bytes,amount,start,signed,wrap,header,List.length_append,len,
    List.append_assoc,Nat.add_sub_cancel_left,Nat.add_assoc]
  rw [Nat.add_comm 66]
  exact ⟨rfl,trivial⟩

theorem body_bounds (kind : Envelope) (early : n ≤ 233) :
    1408 ≤ kind.start n ∧ kind.start n + n ≤ 2110 := by
  obtain ⟨low,_,_,high⟩ := kind.bounds early
  unfold start
  have le : n ≤ kind.amount n := by cases kind <;> simp [amount]
  omega

theorem body_slices (kind : Envelope) (space : Space state work) (early : n ≤ 233) :
    Slice ⟨work,2112⟩ ⟨work,n⟩ ∧ Slice ⟨work,2112⟩ ⟨kind.cursor work n,n⟩ ∧
    (kind.cursor work n).toNat + n < 2^64 ∧
    (⟨work,n⟩ : Region).Disjoint ⟨kind.cursor work n,n⟩ := by
  obtain ⟨low,high⟩ := kind.body_bounds early
  have room := space.workValid
  have src := window_slice (start := 0) (len := n) room (by decide) (by omega)
  simp only [window,BitVec.add_zero] at src
  refine ⟨src,window_slice room (by omega) (by omega),?_⟩
  have eq : (kind.cursor work n).toNat = work.toNat + kind.start n :=
    offset_nat (by omega)
  constructor
  · omega
  intro q left right
  simp only [Region.Contains,eq] at left right
  omega

structure BodyWritten (kind : Envelope) (state work : Address) (x : Input) (sig : Bytes)
    (m t : Memory) : Prop where
  effect : t = m.writeBytes (kind.cursor work (payload x).length) (payload x)
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  full : Buffer t (kind.dest work) (kind.encoded x sig)
  next : kind.cursor work (payload x).length + BitVec.ofNat 64 (payload x).length =
    kind.dest work + BitVec.ofNat 64 (kind.encoded x sig).length

theorem write_body (kind : Envelope) (space : Space state work) (early : (payload x).length ≤ 233)
    (size : kind = .record → sig.length = 64) (prior : Buffer m work (payload x))
    (head : Buffer m (kind.dest work) (kind.front (payload x).length sig)) :
    BodyWritten kind state work x sig m (m.writeBytes (kind.cursor work (payload x).length) (payload x)) := by
  obtain ⟨low,high⟩ := kind.body_bounds early
  obtain ⟨form,pos⟩ := kind.split (x := x) size
  have ptr : kind.cursor work (payload x).length =
      kind.dest work + BitVec.ofNat 64 (kind.front (payload x).length sig).length := by
    rw [cursor,pos,BitVec.ofNat_add,← BitVec.add_assoc,dest]
  refine ⟨rfl,space.kept _ _ _ (by omega),preserve_prefix prior (by omega) (by omega),?_,?_⟩
  · rw [ptr,form]
    exact head.append (by omega)
  · rw [ptr,form,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]

end Discv5.RecordBuild.Envelope
