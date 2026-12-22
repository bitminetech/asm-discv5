import ImportedProofs.Secp256k1Sign.WhoMessageTextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.SendPacket.X86_64 (LocalWrite)
open SendMessage (queue_used_region)

structure SendSeparate (W : Address → Prop) (s : Cpu) : Prop where
  frame : ∀ q, W q → ¬(Region.mk (s.regs.rsp - 64 - 64) 64).Contains q
  child : ∀ q, W q → ¬(Region.mk (s.regs.rsp - 64 - 128) 64).Contains q

theorem SendStart.text {g actual out tr}
    (a : SendStart l s i idx pt keys sig out u)
    (rights : SendRights g actual s i u) (sent : AfterSend s i idx keys out u v tr)
    (h : TextLoans W l s i) (apart : SendSeparate W s) (text : Retains W s u) :
    Retains W s v := by
  have q := a.args
  have result := _root_.X86_64.discv5_send_packet.equal.reference g actual u v tr
    _ _ _ rights.entry q.bytes sent.run
  unfold SendPacket.X86_64.Result at result
  rw [q.capacity,q.used,← enqueue] at result
  apply text.next
  intro addr hit
  have free := (h.separate addr hit).action
  have away : ¬LocalWrite u addr := by
    rintro (z|z)
    · change (Region.mk (u.regs.rsp - 64) 64).Contains addr at z
      rw [a.call.stack] at z
      exact apart.frame addr hit z
    · change (Region.mk (u.regs.rsp - 128) 64).Contains addr at z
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

theorem EncodedPacket.loaded {P tr} (x : EncodedPacket l P s i idx pt keys sig code t tr v)
    (loan : ∀ q, W q → code q) (text : Retains W s t)
    (exit : canonical (s.rip + 593) = true) :
    Loaded W s [(.test .encoded,v)] ∧ Retains W s (afterEncoding l v) := by
  obtain ⟨peer,tick,run⟩ := x.execute
  have eq := _root_.X86_64.discv5_packet_encode.equal
  have restore := eq.abi _ _ _ _ _ _ _ _ peer tick t x.rights tr v run
  have ip : v.rip = s.rip + 525 := restore.1.trans x.start.call.back
  obtain ⟨_,_,effect⟩ := eq.reference _ _ _ _ _ _ _ _ peer tick t x.rights tr v run
  have result : Retains W s v := text.update (fun q hit => effect.shared q (.inl (.inl (loan q hit))))
  exact ⟨Loaded.single ip result,result.via (encoded_check l v s.rip restore.2.2.1 ip exit).2.2.2.1⟩

end Discv5.OnWhoareyou.X86_64
