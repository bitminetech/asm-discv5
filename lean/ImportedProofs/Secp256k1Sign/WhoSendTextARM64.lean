import ImportedProofs.Secp256k1Sign.WhoWireTextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


open Crypto.Baseline (Region)
open Discv5.SendPacket.ARM64 (LocalWrite)
open SendMessage (queue_used_region)

structure SendSeparate (W : Address → Prop) (s : State) : Prop where
  frame : ∀ q, W q → ¬(Region.mk (s.sp - 96 - 96) 96).Contains q
  child : ∀ q, W q → ¬(Region.mk (s.sp - 96 - 192) 96).Contains q

theorem PlainArgs.located {e : Edge} (args : PlainArgs l e)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e))) (text : ReadableFrame W s t) :
    Located W s (enter l e t) ∧ ReadableFrame W s (invokeSite l e t) := by
  obtain ⟨pos,_,mem,_⟩ := args t _ pc
  refine ⟨(Located.single pc text).append (Located.single (b := .call e) pos (text.via mem)),text.via ?_⟩
  rw [invokeSite,show block l (.call e) = [branch l e] from rfl,call_effect _ _ _ _ pos]
  exact mem

theorem SendStart.installed {actual out tr}
    (a : SendStart l s i idx pt keys sig out u)
    (rights : SendRights actual s i u) (sent : AfterSend s i idx keys out u v tr)
    (h : TextLoans W l s i) (apart : SendSeparate W s) (text : ReadableFrame W s u) :
    ReadableFrame W s v := by
  have q := a.args
  have result := _root_.ARM64.discv5_send_packet.equal.reference actual u v tr
    _ _ _ rights.entry q.bytes sent.run
  unfold SendPacket.ARM64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
  apply text.cells
  intro addr hit
  have free := (h.separate addr hit).action
  have away : ¬LocalWrite u addr := by
    rintro (z|z)
    · change (Region.mk (u.sp - 96) 96).Contains addr at z
      rw [a.call.stack] at z
      exact apart.frame addr hit z
    · change (Region.mk (u.sp - 192) 96).Contains addr at z
      rw [a.call.stack] at z
      exact apart.child addr hit z
  by_cases room : sendLength out.wire ≤ i.send.capacity - 24 - i.send.used
  · rw [queue_fits room] at result
    obtain ⟨record,used⟩ := queue_regions q
    apply result.2 addr away
    · rw [record]
      exact fun bad => free ((queue_record_region a.valid a.data.packet room).2.1.2 addr bad)
    · rw [used]
      exact fun bad => free ((queue_used_region a.valid).2.2 addr bad)
  · rw [queue_short (wire := out.wire) (i := i.send) (Nat.lt_of_not_le room)] at result
    exact result addr away

theorem Separate.request_byte {q} (h : Separate s i q) (v : i.layout.Valid i.send)
    (j : Fin 32) (off b : Nat) (inside : off + b < 152) :
    q ≠ request i j.val + BitVec.ofNat 64 off + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  intro eq
  have sub := RequestDispatch.record_inside v j.isLt
  apply h.held
  rw [eq]
  exact .inl (sub.2 _ (caller_region_contains_offset _ sub.1 (off + b) inside))

end Discv5.OnWhoareyou.ARM64
