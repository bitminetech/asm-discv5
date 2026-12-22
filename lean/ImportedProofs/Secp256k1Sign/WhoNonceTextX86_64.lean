import ImportedProofs.Secp256k1Sign.WhoSendTextX86_64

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


theorem NonceStart.loaded {out : PacketEncode.Output} {g tr}
    (x : NonceStart l s i idx keys out u) (entry : Copy.X86_64.Entry g u)
    (run : Copy.X86_64.Completed u v tr) (valid : i.layout.Valid i.send)
    (h : TextLoans W l s i) (text : Retains W s u) :
    Loaded W s (callVisits l .resend v) ∧ Retains W s (invokeSite l .resend v) := by
  obtain ⟨active,ip,moved⟩ := x.call.leave entry run
  have copied : Retains W s v := by
    apply text.update
    intro q hit
    apply moved.frame
    exact fun n hn => (h.separate q hit).request_byte valid idx 112 n (by omega)
  obtain ⟨pc,live,_,mem,sp,_⟩ := prepare_resend v active.live
  rw [show v.regs.get .rbx = _ from active.slot,show v.regs.get .r15 = _ from active.work] at mem
  have pos : (execute resendArgs v).rip = s.rip + 588 := by rw [pc,ip,BitVec.add_assoc];rfl
  refine Retains.afterArgs h ip copied pos live (sp.trans active.stack) ?_
  rw [resend_decoded]
  generalize execute resendArgs v = z at *
  change z.mem = stampBytes i idx.val v.mem at mem
  apply copied.next
  intro q hit
  rw [mem,stampBytes,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  · rw [markBytes,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    intro n hn
    change n < 1 at hn
    exact (h.separate q hit).request_byte valid idx 124 n (by omega)
  · intro n hn
    change n < 8 at hn
    exact (h.separate q hit).request_byte valid idx 128 n (by omega)

end Discv5.OnWhoareyou.X86_64
