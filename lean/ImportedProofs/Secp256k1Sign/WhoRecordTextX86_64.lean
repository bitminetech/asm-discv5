import ImportedProofs.Secp256k1Sign.WhoSenderTextX86_64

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


open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.ARM64.Imported (read8_of_cell)

theorem Retains.update (h : Retains W s t)
    (keep : ∀ q, W q → (byteView u.mem).read8 q = (byteView t.mem).read8 q) :
    Retains W s u := h.next keep

theorem AtSequence.text (x : AtSequence s i j pt keys sig t)
    (ok : canonical (s.rip + 455) = true) (h : TextLoans W l s i) (text : Retains W s t) :
    Retains W s (checkRecord t) := by
  apply text.update
  intro q hit
  exact (congrArg (fun m : Arm64.Memory => m.read8 q) (x.updates ok)).trans
    (read8_of_cell q (record_frame (m := byteView t.mem) x.kept.valid (h.separate q hit).held))

theorem RecordStart.loaded {g} (x : RecordStart g l s i j pt keys sig t)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l .copyRecord t) ∧ Retains W s (invokeSite l .copyRecord t) := by
  have a := x.choice.active
  obtain ⟨ip,live,_,mem,sp,_⟩ := prepare_copy_record t a.live
  have pos : (execute copyRecordArgs t).rip = s.rip + 450 := by
    rw [ip,x.choice.older_pc x.yes,BitVec.add_assoc];rfl
  refine Retains.afterArgs h (x.choice.older_pc x.yes) text pos live (sp.trans a.stack) ?_
  rw [copy_record_decoded]
  generalize execute copyRecordArgs t = z at *
  apply text.update
  intro q hit
  rw [mem,show t.regs.get .r12 = _ from a.header,show t.regs.get .rbp = _ from a.state,
    byteView_write64,byteView_read64]
  exact read8_of_cell q (marked_frame (m := byteView t.mem) x.choice.kept.valid (h.separate q hit).held)

def recordVisits (l : LinkLayout) (i : Input) (t : Cpu) : Visits :=
  if older i then callVisits l .copyRecord t else []

theorem RecordPath.loaded {tr g} (a : RecordPath l g s i idx pt keys sig t v tr)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (recordVisits l i t) ∧ Retains W s v := by
  rw [recordVisits]
  split
  next yes =>
    obtain ⟨start,run⟩ := a.copy yes
    obtain ⟨path,call⟩ := start.loaded h text
    have site := start.prepare.1
    refine ⟨path,call.next ?_⟩
    intro q hit
    exact (site.leave start.entry run).2.2.frame q
      (record_away a.choice.kept.valid start.input (h.separate q hit).held)
  next no =>
    rw [(a.skip (Bool.eq_false_iff.mpr no)).1]
    exact ⟨by simp [Loaded],text⟩

end Discv5.OnWhoareyou.X86_64
