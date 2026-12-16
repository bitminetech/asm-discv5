import ImportedProofs.Discv5PacketEncode.BeforeBody

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address)
open Arm64 (Memory)

/-- Raw oversized record lengths are rejected before consulting their
    payload. All other inputs use the pinned packet encoder. -/
def StatusMatches (code : Address) : Except Error Output → Prop
  | .ok _ => code = 0
  | .error .invalidPacket => code = 6
  | .error .bufferTooSmall => code = 1
  | .error (.protocol _) | .error (.encryption _) => False

structure Result (l : Layout) (f : Frame) (i : Input) (text : Address → Prop)
    (m n : Memory) (status : Address) : Prop where
  reference : StatusMatches status (l.expected i)
  checked : status = (l.statusChoice i).status
  sufficient : 1304 ≤ l.packet.bytes → status ≠ 1
  short : status = 1 → ∃ a, authdata i = .ok a ∧
    totalLength i a ≤ 1280 ∧ l.packet.bytes < 24 + totalLength i a
  shared : ∀ q, (packetScope l f text).shared q → n.read8 q = m.read8 q
  unchanged : SameBytes m n l.inputArea
  failure : status ≠ 0 → SameBytes m n l.header ∧ SameBytes m n l.packet
  success : status = 0 → ∃ a, prepare i = .ok a ∧
    l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
    (aadList i a).WellFormed ∧ (wireList l i a).WellFormed ∧
    (resultBytes i a).size ≤ 1280 ∧ Outputs n l i a

variable {l : Layout} {f : Frame} {i : Input} {text : Address → Prop}
    {m n t : Memory} {status : Address} {a : Authdata}

theorem Layout.Valid.match_status (v : l.Valid i) :
    StatusMatches (l.statusChoice i).status (l.expected i) ∧
    ((l.statusChoice i).status = 1 → ∃ a, authdata i = .ok a ∧
       totalLength i a ≤ 1280 ∧ l.packet.bytes < 24 + totalLength i a) := by
  have correct := v.check
  cases e : l.statusChoice i <;> rw [e] at correct
  · have bad : l.expected i = .error .invalidPacket := correct
    rw [bad]
    exact ⟨rfl,fun h => False.elim ((by decide : (6 : Address) ≠ 1) h)⟩
  · obtain ⟨bad,a,ok,bound,small⟩ := correct
    rw [bad]
    rw [v.capacity] at small
    exact ⟨rfl,fun _ => ⟨a,ok,bound,small⟩⟩
  · obtain ⟨a,_,_,_,ok,_⟩ := correct
    rw [ok]
    exact ⟨rfl,fun h => False.elim ((by decide : (0 : Address) ≠ 1) h)⟩

theorem StackChanges.input (run : StackChanges l f text m n) (w : Workspace l f i text) :
    SameBytes m n l.inputArea := by
  refine ⟨w.valid.inputArea_valid,?_⟩
  intro q inside
  have hit := l.input_subset q inside
  exact run q (.inr (.inr (.inl hit))) (fun h => w.header q ⟨h,hit⟩)

theorem failed_result (w : Workspace l f i text) (code : status = (l.statusChoice i).status)
    (failed : (l.statusChoice i).status ≠ 0) (run : StackChanges l f text m n) :
    Result l f i text m n status := by
  subst status
  obtain ⟨reference,short⟩ := w.valid.match_status
  exact ⟨reference,rfl,w.valid.sufficient,short,run.shared w,run.input w,
    fun _ => ⟨⟨w.valid.header.1,fun q h => run q (.inr (.inr (.inl h))) (fun st => w.header q ⟨st,h⟩)⟩,
      ⟨w.valid.packet.1,fun q h => run q (.inr (.inr (.inr h))) (fun st => w.packet q ⟨st,h⟩)⟩⟩,
    fun h => False.elim (failed h)⟩

theorem written_result (w : Workspace l f i text) (code : status = 0)
    (ok : prepare i = .ok a) (reference : l.expected i = .ok ⟨clear i a,resultBytes i a⟩)
    (prior : StackChanges l f text m t)
    (frame : ReturnFrame l f text t n) (out : Outputs n l i a) :
    Result l f i text m n status := by
  subst status
  have sizes := buffer_sizes w.valid ok
  have statusEq := w.valid.match_status.1
  rw [reference] at statusEq
  have short : (0 : Address) ≠ 1 := by decide
  have checked : (l.statusChoice i).status = 0 := statusEq
  exact ⟨by rw [reference]; rfl,checked.symm,fun _ => short,fun h => False.elim (short h),
    fun q h => (frame.shared q h).trans (prior.shared w q h),(prior.input w).trans frame.input,
    fun h => False.elim (h rfl),fun _ => ⟨a,ok,reference,sizes.aad,sizes.wire,sizes.wireBound,out⟩⟩

end Discv5.PacketEncode
