import ImportedProofs.Secp256k1PointAffine.X86_64.Prefix

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants move move_effect)

def ProductSite.startOffset : ProductSite → Nat
  | .xProduct => 0x55
  | .xDecode => 0x66
  | .yProduct => 0x79
  | .yDecode => 0x8c

def ProductSite.coordinate : ProductSite → Val
  | .xProduct | .xDecode => 0
  | .yProduct | .yDecode => 32

def ProductSite.isDecode : ProductSite → Bool
  | .xProduct | .yProduct => false
  | .xDecode | .yDecode => true

def ProductSite.continueAt (site : ProductSite) (base : Val) : Val :=
  base + BitVec.ofNat 64 (site.branchOffset + 5)

def ProductSite.ready (site : ProductSite) (s : Cpu) : Cpu := execute site.prepare s

def ProductSite.callee (site : ProductSite) (s : Cpu) : Cpu := step site.call (site.ready s)

structure ProductPrepared (site : ProductSite) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 site.branchOffset
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rdi = s.regs.get .rbx + site.coordinate
  lhs : t.regs.get .rsi = (if site.isDecode then s.regs.get .rbx else s.regs.get .rbp) + site.coordinate
  rhs : t.regs.get .rdx = s.regs.get .rsp + (if site.isDecode then 32 else 0)
  table : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem
  retained : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none

private theorem lea_effect (dst src : GPR) (off : Val) (len : Nat) (s : Cpu)
    (live : s.ms = none) :
    step (leaq dst src off len) s = {s with
      regs := s.regs.set dst (s.regs.get src + off), rip := s.rip + BitVec.ofNat 64 len} := by
  rw [leaq, step_lea .q dst _ live rfl]
  simp [Value.writeView_q, Ea.offset]

set_option linter.unusedSimpArgs false in
theorem ProductSite.prepare_effect (site : ProductSite) {base : Val} (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.startOffset) (live : s.ms = none) :
    ProductPrepared site base s (site.ready s) := by
  cases site <;>
    simp only [ProductSite.ready, ProductSite.prepare, execute, List.foldl_cons, List.foldl_nil, move_effect, lea_effect, live]
  all_goals
    constructor
    all_goals
      try intro r di si dx cx
      simp (config := {decide := true}) [pc, live, ProductSite.startOffset, ProductSite.branchOffset,
        ProductSite.coordinate, ProductSite.isDecode, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
        Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne,
        Regs.get_set_same, BitVec.add_assoc, Ne.symm, *]

theorem ProductSite.prepare_checked (site : ProductSite) :
    checkFragment site.startOffset site.prepare = true := by cases site <;> decide +kernel

theorem ProductSite.prepare_grants (site : ProductSite) (a : Crypto.Baseline.Authority) (s : Cpu) :
    DataGrants a site.prepare s := by
  cases site <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem ProductSite.decoded (site : ProductSite) : decodeAt site.branchOffset = some site.call :=
  by cases site <;> decide +kernel

def mulBase (base : Val) : Val := base + BitVec.ofNat 64 multiplyOffset

structure ProductCalled (site : ProductSite) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = mulBase base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  destination : t.regs.get .rdi = s.regs.get .rbx + site.coordinate
  lhs : t.regs.get .rsi = (if site.isDecode then s.regs.get .rbx else s.regs.get .rbp) + site.coordinate
  rhs : t.regs.get .rdx = s.regs.get .rsp + (if site.isDecode then 32 else 0)
  table : t.regs.get .rcx = s.regs.get .r15
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (site.continueAt base)
  retained : ∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx →
    t.regs.get r = s.regs.get r
  live : t.ms = none

attribute [local irreducible] ProductSite.ready

theorem ProductSite.call_effect (site : ProductSite) {base : Val} {s : Cpu}
    (prepared : ProductPrepared site base s (site.ready s))
    (target : canonical (mulBase base) = true) :
    ProductCalled site base s (site.callee s) := by
  have next : (site.ready s).rip + 5#64 = site.continueAt base := by
    rw [prepared.pc, ProductSite.continueAt, BitVec.ofNat_add, BitVec.add_assoc]
  have address : (site.ready s).rip + 5#64 +
      BitVec.ofNat 64 (multiplyOffset - (site.branchOffset + 5)) = mulBase base := by
    rw [next, ProductSite.continueAt, mulBase, BitVec.add_assoc]
    congr 1
    cases site <;> decide +kernel
  have stack : (site.ready s).regs.get .rsp - (8 : Val) = s.regs.get .rsp - 8#64 :=
    congrArg (· - (8 : Val)) prepared.stack
  unfold ProductSite.callee ProductSite.call
  rw [step_call_rel _ prepared.live (by rw [address]; exact target), address, next, stack, prepared.memory]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, prepared.live⟩
  · rw [Regs.get_set_same]
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.destination
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.lhs
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.rhs
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prepared.table
  · intro r sp di si dx cx
    rw [Regs.get_set_ne _ _ _ _ sp.symm]
    exact prepared.retained r di si dx cx

end Discv5.Imported.Secp256k1PointAffine.X86_64
