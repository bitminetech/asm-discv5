import ImportedProofs.Secp256k1Verify.X86_64.RZeroReject
import ImportedProofs.Secp256k1Verify.X86_64.RBoundPath
import ImportedProofs.Secp256k1Verify.X86_64.Constants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length modulusWordsAt)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def rValue (s : Cpu) := (digestWords (byteView s.mem) (s.regs.get .rdx)).value

structure RTest (s t u : Cpu) : Prop where
  pc : u.rip = s.rip + (if rValue s < order then 0x89#64 else 0x453#64)
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 888#64
  verdict : u.regs.get .rbp = 0#64
  output : u.regs.get .rbx = s.regs.get .rcx
  signature : u.regs.get .r14 = s.regs.get .rdx
  hash : u.regs.get .r13 = s.regs.get .rsi
  modulus : u.regs.get .r15 = s.rip + 0x1830#64
  memory : u.mem = t.mem
  scalar : (words u).value = rValue s

def RGateTrace (s t : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ lift, LiftReturned s t ∧ LiftTrace s t a lift ∧ t.regs.get .rax = 0#64 ∧ LoadedR s t (loadedR t) ∧
    (execute rZeroGate (loadedR t)).rip = s.rip + 0x68#64 ∧
    (execute rZeroGate (loadedR t)).regs.get .r15 = s.rip + 0x1830#64 ∧
    (execute rZeroGate (loadedR t)).ms = none ∧
    events = ((lift ++ rPrefixTrace t) ++ parentTrace rZeroGate (loadedR t)) ++
      parentTrace rBoundGate (execute rZeroGate (loadedR t))

theorem Entry.r_gate_trace {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (scopeGrant : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (nonzero : rValue s ≠ 0) :
    ∃ t u events, LiftReturned s t ∧ LinkedReplay (family s.rip) a s events u ∧
      RTest s t u ∧ RGateTrace s t a events ∧ events.length ≤ maxSteps + 40 := by
  obtain ⟨t, firstEvents, first, ret, budget, traced⟩ := h.lift_return scopeGrant
  have key : t.regs.get .rax = 0#64 := by
    rcases ret.status with success | failure
    · exact success
    · have contradiction := ret.value
      rw [failure, if_neg (by decide : (5#64 : Val) ≠ 0)] at contradiction
      rcases lifted : liftX (inputTag s) (inputX s) with _ | p
      · exact False.elim (validKey lifted)
      · simp [lifted] at contradiction
  let code := h.executable .verify
  obtain ⟨lead, read⟩ := h.read_r_stage ret key (first.keeps_code code (h.code .verify))
  let v := execute rZeroGate (loadedR t)
  obtain ⟨gate, tested⟩ := h.check_zero_r read ((first.append lead).keeps_code code (h.code .verify))
  have computed : (words (loadedR t)).value = rValue s := by rw [read.scalar, h.r_preserved ret]; rfl
  have vPC : v.rip = s.rip + 0x68#64 := by rw [tested.pc, computed, if_neg nonzero]
  have vPtr : v.regs.get .r15 = s.rip + 0x1830#64 := (tested.registers .r15 (by decide)).trans read.bound
  have vMem : v.mem = t.mem := tested.memory.trans read.memory
  let via := (first.append lead).append gate
  obtain ⟨bound, checked⟩ := h.check_r_bound vPC tested.live vPtr (via.keeps_code code (h.code .verify))
  let u := execute rBoundGate v
  have vWords : words v = words (loadedR t) := by
    unfold words
    rw [tested.registers .r8 (by decide), tested.registers .r9 (by decide),
      tested.registers .r10 (by decide), tested.registers .r11 (by decide)]
  have uWords : words u = words v := by
    unfold words
    rw [checked.registers .r8 (by decide), checked.registers .r9 (by decide),
      checked.registers .r10 (by decide), checked.registers .r11 (by decide)]
  have boundWord : (modulusWordsAt v).value = order := by
    let slot := regionSlice (linked s) 0x1830 32
    have fits : 0x1830 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
    have stable : ∀ p, slot.Contains p → t.mem.read p = s.mem.read p := by
      intro p hit
      apply h.lift_return_outside ret p
      exact fun stk => h.stackCode p ⟨stk, regionSlice_inside _ _ _ h.image.extent fits p hit⟩
    have agrees := read_limbs_of_agreement s.mem t.mem slot (regionSlice_valid _ _ _ h.image.extent fits)
      (by change 32 ≤ 32; decide) stable
    have form : modulusWordsAt v = readLimbs t.mem slot.base := by
      unfold modulusWordsAt readLimbs
      rw [vPtr, vMem]
      rfl
    rw [form, agrees]
    exact curve.orderValue
  refine ⟨t, u, _, ret, via.append bound,
    ⟨?_, checked.live, ?_, ?_, ?_, ?_, ?_, ?_, checked.memory.trans vMem, ?_⟩, ⟨firstEvents,ret,traced,key,read,vPC,vPtr,tested.live,rfl⟩,?_⟩
  · rw [checked.pc, vWords, computed, boundWord]
  · exact (checked.registers .rsp (by decide)).trans ((tested.registers .rsp (by decide)).trans read.stack)
  · exact (checked.registers .rbp (by decide)).trans ((tested.registers .rbp (by decide)).trans read.result)
  · exact (checked.registers .rbx (by decide)).trans ((tested.registers .rbx (by decide)).trans read.output)
  · exact (checked.registers .r14 (by decide)).trans ((tested.registers .r14 (by decide)).trans read.signature)
  · exact (checked.registers .r13 (by decide)).trans ((tested.registers .r13 (by decide)).trans read.digest)
  · exact (checked.registers .r15 (by decide)).trans vPtr
  · rw [uWords, vWords, computed]

  · simp only [rPrefixTrace, List.length_append, parent_trace_length]
    change firstEvents.length + (2 + 1 + 8) + 5 + 9 ≤ maxSteps + 40
    omega


theorem Entry.r_gate {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (scopeGrant : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (nonzero : rValue s ≠ 0) :
    ∃ t u events, LiftReturned s t ∧ LinkedReplay (family s.rip) a s events u ∧
      RTest s t u ∧ events.length ≤ maxSteps + 40 := by
  obtain ⟨t,u,events,lifted,replay,test,_,bound⟩ := h.r_gate_trace curve scopeGrant validKey nonzero
  exact ⟨t,u,events,lifted,replay,test,bound⟩

theorem Entry.reject_large_r {s : Cpu} {a : Authority} (h : Entry s a) (curve : CurveConstants s)
    (scopeGrant : ScopedAuthority (scope s) a)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (large : order ≤ rValue s) :
    ∃ u out events, LinkedReplay (family s.rip) a s events out ∧ Finished s u out ∧
      out.mem.readSize .q (s.regs.get .rcx) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.read p = s.mem.read p) ∧
      events.length ≤ maxSteps + 50 := by
  have positive : 0 < order := by decide
  have nonzero : rValue s ≠ 0 := by omega
  obtain ⟨t, u, lead, ret, first, r, budget⟩ :=
    h.r_gate curve scopeGrant validKey nonzero
  have pc : u.rip = s.rip + 0x453#64 := by rw [r.pc, if_neg (by omega)]
  obtain ⟨tail, done⟩ := h.publish_and_leave pc r.live r.stack r.output
    (by rw [r.memory]; exact h.lift_return_link ret)
    (fun i => by rw [r.memory]; exact h.lift_return_saved ret i)
    (first.keeps_code (h.executable .verify) (h.code .verify))
  refine ⟨u, finished u, lead ++ publishTrace u, first.append tail, done, done.resultWord.trans r.verdict, ?_, ?_⟩
  · intro p outsideStack outsideOutput
    rw [done.memory p outsideOutput, r.memory]
    exact h.lift_return_outside ret p outsideStack
  · simp only [publishTrace, List.length_append, parent_trace_length]
    change lead.length + (2 + 8) ≤ maxSteps + 50
    omega

end Discv5.Imported.Secp256k1Verify.X86_64
