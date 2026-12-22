import Proofs.Discv5IDVerifyARM64SupplierSerial

namespace Discv5.IDVerify.Supplier.ARM64
open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1.Verify (scalarAt)
open Crypto.Secp256k1.Verify.ARM64 (borrowScope)
open Discv5.IDVerify.ARM64
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

variable {layout : LinkLayout} {s t u v : State} {base pc : Addr}
  {events : List InstructionObservation} {i : Input}

private def span (p : Arm64.Program) : Region := ⟨p.base, p.code.length⟩

private theorem fetch_inside {prog : Arm64.Program} {pc : BitVec 64} {op : Arm64.Instr}
    (valid : (span prog).Valid) (fetched : prog.fetch pc = some op) : (span prog).Contains pc := by
  let off := (pc - prog.base).toNat
  have inside : off < prog.code.length := by
    by_contra outside
    have dropped : prog.code.drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if (prog.externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match prog.code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some op at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  have restore : (span prog).base + BitVec.ofNat 64 off = pc := by
    change prog.base + BitVec.ofNat 64 (pc - prog.base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

private theorem unary_text (b : Addr) : text b (.scalar 1) = ⟨b + 3344#64,896⟩ := by
  have loc : (images b (.scalar 1)).base = b + 3344#64 := by
    change b + 3344#64 - _ + _ = _
    rw [BitVec.sub_add_cancel]
  unfold text
  rw [loc]; rfl

theorem Site.text_extent (z : Site base s) (i : Image) : (text base i).Valid := by
  cases i with
  | wrapper => exact z.text_valid .wrapper trivial
  | lift r => exact z.text_valid (.lift r) trivial
  | product r => exact z.text_valid (.product r) trivial
  | inverse r => exact z.text_valid (.inverse r) trivial
  | scalar j =>
    by_cases eq : j = 1
    · subst j
      rw [unary_text]
      have valid := z.valid
      simp only [region,Region.Valid] at valid ⊢
      bv_omega
    · apply z.text_valid
      have cases8 : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold required <;> decide

theorem Site.boundary (z : Site base s)
    (run : LinkedExecution (images base) t events u)
    (off : ¬ (region base).Contains pc) :
    ∀ e ∈ events, e.pc ≠ pc := by
  induction run with
  | nil => simp
  | @step before _ _ r _ _ _ fetch _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro eq
      change before.pc = pc at eq
      have hit := fetch_inside (prog := images base r) (z.text_extent r) fetch
      exact off (eq ▸ text_inside z.valid (image_held base r _ hit))
    · exact ih _ tail

theorem Serial.unique {other : List InstructionObservation}
    (a : Serial base i t events u) (b : Serial base i t other v)
    (z : Site base s) (off : ¬ (region base).Contains (t.readReg64 .lr)) :
    events = other ∧ u = v :=
  FetchedTrace.firstReturn_trace_unique (layout := .unixRunner) (base := 0)
    (linked_trace a.run) a.returned (z.boundary a.run off)
    (linked_trace b.run) b.returned (z.boundary b.run off)

theorem serial_pair {a b : State}
    (entry : CallerEntry layout s) (h : Hashed s t)
    (loader : Loader layout s) (tab : Table s.mem (verifyAddress s.pc layout))
    (entry' : CallerEntry layout a) (h' : Hashed a b)
    (loader' : Loader layout a) (tab' : Table a.mem (verifyAddress a.pc layout))
    (pub : PublicInput s a) :
    ∃ x y tr, Serial (verifyAddress s.pc layout) (inputs s) (verifyChild layout s t) tr x ∧
      Serial (verifyAddress a.pc layout) (inputs a) (verifyChild layout a b) tr y := by
  let left := prepare entry h loader tab 0
  let right := prepare entry' h' loader' tab' 0
  have eq : verifyAddress a.pc layout = verifyAddress s.pc layout := by rw [pub.geometry.pc]
  have same {l r : Addr} (c : VerifyCall l) (d : VerifyCall r) (hr : r = l)
      (p : VerifyRegisters s c.cpu layout) (q : VerifyRegisters a d.cpu layout)
      (x : Inputs c (inputs s)) (y : Inputs d (inputs a)) :
      ∃ u v tr, c.Execution (stationary _) tr u ∧ d.Execution (stationary _) tr v := by
    subst r
    obtain ⟨u,v,tr,w,z,_,_⟩ := at_verifier c d (stationary _) (stationary _) p q x y pub
    exact ⟨u,v,tr,w,z⟩
  obtain ⟨_,_,tr,r1,r2⟩ := same left.call right.call eq left.regs right.regs left.data right.data
  obtain ⟨_,regs,mem,_⟩ := prepareVerify entry h
  obtain ⟨_,regs',mem',_⟩ := prepareVerify entry' h'
  obtain ⟨x,p⟩ := actual_serial left.ready left.data (child_access entry h regs mem)
    (materialized entry h loader) r1
  obtain ⟨y,q⟩ := actual_serial right.ready right.data (child_access entry' h' regs' mem')
    (materialized entry' h' loader') r2
  exact ⟨x,y,tr,p,q⟩

end Discv5.IDVerify.Supplier.ARM64
