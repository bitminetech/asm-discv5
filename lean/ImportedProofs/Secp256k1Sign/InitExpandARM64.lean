import ImportedProofs.Secp256k1Sign.InitSupplierARM64

namespace Discv5.Init.ARM64.Expand

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.Secp256k1
open Crypto.Secp256k1.Decompress.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

structure Input (s : State) (d : Fn) (scope : BorrowScope) : Prop where
  key : Encoded s.mem (s.readReg64 .x0) d
  entry : Invocation s.pc s
  rights : ScopedPermissions scope s.mem
  returnSite : ∀ r, (imagesAt s.pc r).fetch (s.readReg64 .lr) = none

structure Together (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  destination : s.readReg64 .x1 = t.readReg64 .x1
  back : s.readReg64 .lr = t.readReg64 .lr

structure Post (s t : State) : Prop where
  running : t.status = .Running
  stackRestored : t.sp = s.sp
  continuation : t.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ p, ¬ (stackBuffer s).Contains p → ¬ (outputBuffer s).Contains p → t.mem.cells p = s.mem.cells p

structure Return (s t : State) (d : Fn) (scope : BorrowScope) (tr : List InstructionObservation) : Prop where
  run : LinkedExecution (imagesAt s.pc) s tr t
  post : Post s t
  first : ∀ event ∈ tr, event.pc ≠ s.readReg64 .lr
  access : ∀ e ∈ tr, CallAccess scope (observedAccessEvent e)
  bound : tr.length ≤ stepBound
  ok : t.readReg64 .x0 = 0
  bytes : octets t.mem (s.readReg64 .x1) 64 = rawPoint d

private theorem events_before_target {base target : BitVec 64} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution (imagesAt base) s events t)
    (outside : ∀ r, (imagesAt base r).fetch target = none) :
    ∀ event ∈ events, event.pc ≠ target := by
  induction run with
  | nil => simp
  | @step start final op routine rest allowed live checked loaded tail ih =>
    intro event member
    rcases List.mem_cons.mp member with first | later
    · subst event
      intro atTarget
      change start.pc = target at atTarget
      rw [atTarget, outside routine] at checked
      contradiction
    · exact ih event later

variable {s t : State} {d e : Fn} {a b : Config} {p q : BorrowScope}

attribute [local irreducible] LiftX.lift LiftX.bytesAt Decompress.reference

theorem Input.finish (h : Input s d p) (valid : a.scalar = some d)
    {u tr} (ran : LinkedExecution (imagesAt s.pc) s tr (runDecoded leave u))
    (done : Finished s.pc s u) (size : tr.length ≤ stepBound) :
    Return s (runDecoded leave u) d p tr := by
  obtain ⟨v,eq,raw⟩ := SupplierPoint.recovered_bytes h.key valid
  have result := done.before.value
  have ref : Decompress.reference (inputBytes s) = some v := eq
  rw [agrees,ref,Decompress.matchesOutput] at result
  have post := done.after
  refine ⟨ran,⟨post.live,post.stack,post.pc,post.saved,?_⟩,
    events_before_target ran h.returnSite,ran.borrowed_accesses h.rights,size,
    post.status.trans result.1,?_⟩
  · rw [post.memory]
    exact done.before.unchanged
  · rw [post.memory]
    exact (SupplierPoint.read_output v result.2).trans raw

theorem Input.run (h : Input s d p) (valid : a.scalar = some d) :
    ∃ tr out, Return s out d p tr := by
  obtain ⟨u,tr,path,post,bound⟩ := h.entry.full
  exact ⟨tr,_,h.finish valid path post bound⟩

theorem pair (h : Input s d p) (k : Input t e q) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d p tr ∧ Return t v e q tr := by
  have same : SamePublic s t := ⟨cpu.stack,cpu.source,cpu.destination,
    SupplierPoint.same_input h.key k.key pub l r,cpu.back⟩
  obtain ⟨bytes,eq,_⟩ := SupplierPoint.recovered_bytes h.key l
  have ref : Decompress.reference (inputBytes s) = some bytes := eq
  rw [Decompress.reference_eq] at ref
  cases ok : LiftX.lift (inputBytes s) with
  | none => rw [ok] at ref;cases ref
  | some point =>
    have other := k.entry
    rw [← cpu.pc] at other
    obtain ⟨u,v,tr,left,right,x,y,bound⟩ := paired_valid h.entry other same ok
    rw [cpu.pc] at right y
    exact ⟨tr,_,_,h.finish l left x bound,k.finish r right y bound⟩

end Discv5.Init.ARM64.Expand
