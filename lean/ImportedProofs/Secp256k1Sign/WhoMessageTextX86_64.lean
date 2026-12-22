import ImportedProofs.Secp256k1Sign.WhoRecordTextX86_64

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


open Discv5.RequestMessage.X86_64 (stack nested temporary output source destination)

theorem MessagePath.loaded {P tr} (a : MessagePath l P s i idx pt keys sig code t v tr)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l .message t) ∧ Retains W s v := by
  have start := a.start
  have valid := start.ready.kept.valid
  obtain ⟨first,call⟩ := (plain_message l).loaded start.ready.pc start.ready.active.stack start.ready.active.live h text
  have args := start.prepare.2.1
  have safe := _root_.X86_64.discv5_request_message.equal.memorySafety _ _ _ _ start.entry a.result.run
  refine ⟨first,call.next ?_⟩
  intro q hit
  have free := h.separate q hit
  have off : ¬messageWrites i q := by
    intro touched
    have room := valid.room
    have sub := SendMessage.offset_within (off := 5472) (n := 5581) valid.scratch.1
      (by omega) (by decide)
    exact free.held (.inr (sub.2 q (message_window valid touched)))
  apply safe.2 q
  rintro ⟨reg,mem,inside⟩
  simp only [RequestMessage.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact free.stack (start.first.2 q inside)
  · exact free.stack (start.second.2 q inside)
  · rw [temporary,source,args.work] at inside
    exact off (.inl inside)
  · rw [output,destination,args.work] at inside
    exact off (.inr inside)

open Crypto.X86_64 (byteView_write64)

theorem AfterMessage.loaded {tr} (x : AfterMessage l s i j pt keys sig t v tr)
    (h : TextLoans W l s i) (text : Retains W s v) :
    Loaded W s (callVisits l .encode v) ∧ Retains W s (invokeSite l .encode v) := by
  obtain ⟨pc,live,_,mem,sp,_⟩ := prepare_encode v x.active.live
  rw [show v.regs.get .r15 = _ from x.active.work] at mem
  have pos : (execute encodeArgs v).rip = s.rip + 520 := by rw [pc,x.pc,BitVec.add_assoc];rfl
  refine Retains.afterArgs h x.pc text pos live (sp.trans x.active.stack) ?_
  rw [encode_decoded]
  generalize execute encodeArgs v = z at *
  apply text.update
  intro q hit
  rw [mem,byteView_write64,byteView_write64,byteView_write64,output_stores]
  exact Crypto.ARM64.Imported.read8_of_cell q (output_frame (m := byteView v.mem) x.kept.valid
    (h.separate q hit).held)

end Discv5.OnWhoareyou.X86_64
