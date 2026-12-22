import ImportedProofs.Secp256k1Sign.WhoRecordTextARM64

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


open Discv5.RequestMessage.ARM64 (stack nested temporary output source destination)

theorem MessagePath.loaded {P tr} (a : MessagePath l P s i idx pt keys sig code t v tr)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (enter l .message t) ∧ Retains W s v := by
  have start := a.start
  have valid := start.ready.kept.valid
  obtain ⟨first,call⟩ := (plain_message l).loaded start.ready.pc text
  have args := start.prepare.2.1
  have safe := _root_.ARM64.discv5_request_message.equal.memorySafety _ _ _ start.entry a.result.run
  refine ⟨first,call.next ?_⟩
  intro q hit
  have free := h.separate q hit
  have off : ¬messageWrites i q := by
    intro touched
    have room := valid.room
    have sub := SendMessage.offset_within (off := 5472) (n := 5581) valid.scratch.1
      (by omega) (by decide)
    exact free.held (.inr (sub.2 q (message_window valid touched)))
  apply safe.2.1 q
  rintro (one|two|tmp|out)
  · exact free.stack (start.first.2 _ one)
  · exact free.stack (start.second.2 _ two)
  · rw [temporary,source,args.work] at tmp
    exact off (.inl tmp)
  · rw [output,destination,args.work] at out
    exact off (.inr out)

theorem AfterMessage.loaded {tr} (x : AfterMessage l s i j pt keys sig t v tr)
    (g : EncodeAccess v) (h : TextLoans W l s i) (text : Retains W s v) :
    Loaded W s (enter l .encode v) ∧ Retains W s (invokeSite l .encode v) := by
  obtain ⟨ip,_,mem,_⟩ := prepare_encode v g.access0 g.access1 g.access2
  rw [x.active.work,output_stores i] at mem
  have pos : (runDecoded (block l (.args .encode)) v).pc = s.pc + 488 := by
    rw [encode_decoded,ip,x.pc,BitVec.add_assoc];rfl
  have called : Retains W s (runDecoded (block l (.args .encode)) v) := by
    rw [encode_decoded]
    generalize runDecoded encodeArgs v = z at *
    apply text.next
    intro q hit
    rw [mem]
    exact output_frame (m := v.mem) x.kept.valid (h.separate q hit).held
  exact ⟨enter_loaded x.pc text pos called,Retains.called pos called⟩

end Discv5.OnWhoareyou.ARM64
