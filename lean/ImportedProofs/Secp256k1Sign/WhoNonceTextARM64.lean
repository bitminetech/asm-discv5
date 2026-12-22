import ImportedProofs.Secp256k1Sign.WhoSendTextARM64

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


open Discv5.Copy.ARM64
open Bucket.ARM64 (write64_bytes)

theorem NonceStart.located {out : PacketEncode.Output} {tr}
    (a : NonceStart l s i idx keys out u) (entry : Entry u) (run : Completed u v tr)
    (stamp : StampAccess v) (valid : i.layout.Valid i.send)
    (h : TextLoans W l s i) (text : ReadableFrame W s u) :
    Located W s (enter l .resend v) ∧ ReadableFrame W s (invokeSite l .resend v) := by
  have copied : ReadableFrame W s v := by
    apply text.cells
    intro q hit
    apply (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ entry run).2.1
    rintro ⟨n,hn,eq⟩
    rw [a.call.len] at hn
    rw [a.call.dst] at eq
    exact (h.separate q hit).request_byte valid idx 112 n (by omega) eq
  obtain ⟨active,ip,_⟩ := a.call.leave entry run
  obtain ⟨pc,_,mem,_⟩ := prepare_resend v stamp.access0 stamp.access1 stamp.access2
  rw [active.slot,active.work] at mem
  have pos : (runDecoded resendArgs v).pc = s.pc + 552 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have saved : ReadableFrame W s (runDecoded resendArgs v) := by
    apply copied.cells
    intro q hit
    change (runDecoded resendArgs v).mem = stamped i idx.val v.mem at mem
    rw [mem,stamped,write64_bytes]
    apply Eq.trans (b := (marked i idx.val v.mem).cells q)
    · apply writeBytes_outside
      rintro ⟨n,hn,eq⟩
      change n < 8 at hn
      exact (h.separate q hit).request_byte valid idx 128 n (by omega) eq
    · have off : q ≠ request i idx.val + 124 := by
        simpa using (h.separate q hit).request_byte valid idx 124 0 (by decide)
      simp only [marked,Memory.write8,if_neg off]
  refine ⟨(Located.single (b := .args .resend) ip copied).append
    (Located.single (b := .call .resend) pos saved),?_⟩
  rw [invokeSite,resend_decoded,show block l (.call .resend) = [branch l .resend] from rfl,
    call_effect l .resend s.pc _ pos]
  exact saved.via rfl

end Discv5.OnWhoareyou.ARM64
