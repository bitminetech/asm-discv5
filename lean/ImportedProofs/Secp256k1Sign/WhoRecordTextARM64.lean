import ImportedProofs.Secp256k1Sign.WhoSenderTextARM64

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


theorem Retains.update {m : Arm64.Memory} (text : Retains W s t) (eq : u.mem = m)
    (frame : ∀ q, W q → m.cells q = t.mem.cells q) : Retains W s u := by
  apply text.next
  intro q hit
  rw [eq]
  exact frame q hit

theorem Retains.called {e : Edge}
    (pos : (runDecoded (block l (.args e)) t).pc = s.pc + BitVec.ofNat 64 (site e))
    (text : Retains W s (runDecoded (block l (.args e)) t)) : Retains W s (invokeSite l e t) := by
  apply text.via
  rw [invokeSite,show block l (.call e) = [branch l e] from rfl,call_effect _ _ _ _ pos]
  rfl

theorem AtSequence.text (a : AtSequence s i j pt keys sig t) (g : CompareAccess t)
    (h : TextLoans W l s i) (text : Retains W s t) : Retains W s (checkRecord t) := by
  exact text.update (a.updates g) (fun q hit => record_frame (m := t.mem) a.kept.valid (h.separate q hit).held)

theorem RecordStart.loaded (x : RecordStart l s i j pt keys sig t)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (enter l .copyRecord t) ∧ Retains W s (invokeSite l .copyRecord t) := by
  obtain ⟨ip,_,mem,_⟩ := prepare_copy_record t x.read x.write
  have pos : (runDecoded (block l (.args .copyRecord)) t).pc = s.pc + 416 := by
    rw [copy_record_decoded,ip,x.choice.older_pc x.yes,BitVec.add_assoc];rfl
  have called : Retains W s (runDecoded (block l (.args .copyRecord)) t) := by
    rw [copy_record_decoded]
    rw [x.choice.active.header,x.choice.active.state] at mem
    generalize runDecoded copyRecordArgs t = z at *
    apply text.next
    intro q hit
    rw [mem]
    exact marked_frame (m := t.mem) x.choice.kept.valid (h.separate q hit).held
  exact ⟨enter_loaded (x.choice.older_pc x.yes) text pos called,Retains.called pos called⟩

def recordVisits (l : LinkLayout) (i : Input) (t : State) : Visits :=
  if older i then enter l .copyRecord t else []

theorem RecordPath.loaded {tr} (a : RecordPath l s i idx pt keys sig t v tr)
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
    apply (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ start.entry run).2.1
    rintro ⟨n,hn,eq⟩
    rw [site.len] at hn
    rw [site.dst] at eq
    exact record_away a.choice.kept.valid start.input (h.separate q hit).held n hn eq
  next no =>
    rw [(a.skip (Bool.eq_false_iff.mpr no)).1]
    exact ⟨by simp [Loaded],text⟩

end Discv5.OnWhoareyou.ARM64
