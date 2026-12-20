import Models.Discv5IDSignArchive
import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.FirstX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess DataRace)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.SHA (stablePlatform)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

/-- Distances from the linked Hash wrapper to each external digest entry. -/
def shaDistance : LinkLayout → Int
  | .linuxNode => 0x4be0
  | .unixRunner => 0x46a0
  | .macosNode => 0x4e10
  | .windows => -0x57f0

def keccakDistance (layout : LinkLayout) : Int := shaDistance layout + 0x4b0

def linkedSHA (layout : LinkLayout) (base : Val) : Val :=
  hashAddress layout base + BitVec.ofInt 64 (shaDistance layout)

def linkedKeccak (layout : LinkLayout) (base : Val) : Val :=
  hashAddress layout base + BitVec.ofInt 64 (keccakDistance layout)

def shaRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (shaDistance layout - 74)).toNat

def keccakRelocation (layout : LinkLayout) : UInt32 :=
  UInt32.ofNat (BitVec.ofInt 32 (keccakDistance layout - 81)).toNat

theorem relocation (layout : LinkLayout) (base : Val) :
    Discv5.Hash.X86_64.CallRelocation (hashAddress layout base) (linkedSHA layout base)
      (linkedKeccak layout base) (shaRelocation layout) (keccakRelocation layout) := by
  have first : linkedSHA layout base - (hashAddress layout base + 74) =
      BitVec.ofInt 64 (shaDistance layout) - 74 := by unfold linkedSHA; bv_omega
  have second : linkedKeccak layout base - (hashAddress layout base + 81) =
      BitVec.ofInt 64 (keccakDistance layout) - 81 := by unfold linkedKeccak; bv_omega
  constructor
  · rw [first]; cases layout <;> decide +kernel
  · rw [second]; cases layout <;> decide +kernel

/-- The caller supplies the input/output layout and exclusive stack. The
linker supplies all executable code and read-only tables at one load slide. -/
structure Invocation (layout : LinkLayout) (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  outer : BorrowScope
  caller : Authority
  signer : Authority
  digest : Authority
  resources : Resources outer layout cpu caller signer digest (linkedSHA layout base)
    (linkedKeccak layout base) (shaRelocation layout) (keccakRelocation layout)
  aligned : ∀ reg ∈ ([GPR.rdi,.rsi,.rdx,.rcx,.r8] : List GPR), (cpu.regs.get reg).toNat % 8 = 0
  privateArea : ∀ p, (stack cpu).Contains p ∨ (output cpu).Contains p → outer.exclusive p
  separate : ∀ p, (output cpu).Contains p → ¬preimageAddress cpu p
  continuation : ContinuationApart cpu.rip (linkedSHA layout base) layout (returnPC cpu)

variable {layout : LinkLayout} {base : Val}

abbrev Invocation.Environment (c : Invocation layout base) := Crypto.X86_64.Environment c.outer

def Invocation.Scheduled (c : Invocation layout base) (env : c.Environment)
    (tick : Nat) (trace : List InstructionObservation) (out : Cpu) : Prop :=
  Execution env layout c.caller c.signer (linkedSHA layout base) (linkedKeccak layout base)
    (shaRelocation layout) (keccakRelocation layout) tick c.cpu out trace ∧
    out.rip = returnPC c.cpu ∧ ∀ e ∈ trace, e.pc ≠ returnPC c.cpu

def Invocation.Published (c : Invocation layout base) (out : Cpu) : Prop :=
  let answer := reference (inputs c.cpu)
  (answer.toOption = none → ∀ i : Fin 64,
    out.mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i.val) =
      c.cpu.mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i.val)) ∧
  (∀ b, answer = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
    out.mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec)

def Invocation.Public (a b : Invocation layout base) : Prop :=
  PublicInput a.cpu b.cpu ∧ status (reference (inputs a.cpu)) = status (reference (inputs b.cpu))

def layoutRequirements (layout : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes layout
  reference := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputs c.cpu))) ∧ c.Published out
  abi := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      stablePlatform out = stablePlatform c.cpu
  memorySafety := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      (∀ e ∈ trace, CallAccess c.outer (InstructionObservation.access e)) ∧
      ∀ p, c.outer.protected p → ¬c.outer.exclusive p → out.mem.read p = c.cpu.mem.read p
  termination := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ trace.length ≤ budget layout c.cpu ∧ out.ms = none
  concurrency := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, ∀ step cpu, ¬DataRace (InstructionObservation.access e) (env.event step cpu)
  publicTrace := ∀ base (a b : Invocation layout base) (ea : a.Environment) (eb : b.Environment) ta tb, a.Public b →
    ∃ outA outB trace, a.Scheduled ea ta trace outA ∧ b.Scheduled eb tb trace outB
  disclosure := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧ c.Published out ∧
      (out.regs.get .rax ≠ 0 → ∀ i : Fin 64,
        out.mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i.val) =
          c.cpu.mem.read (c.cpu.regs.get .r8 + BitVec.ofNat 64 i.val))
  timing := ∀ base (a b : Invocation layout base) (ea : a.Environment) (eb : b.Environment) ta tb
    (cost : InstructionObservation → Nat), a.Public b →
      ∃ outA outB seenA seenB, a.Scheduled ea ta seenA outA ∧ b.Scheduled eb tb seenB outB ∧
        (seenA.map cost).sum = (seenB.map cost).sum
  effects := ∀ base (c : Invocation layout base) (env : c.Environment) tick,
    ∃ out trace, c.Scheduled env tick trace out ∧
      ∀ e ∈ trace, (∀ p, ¬(InstructionObservation.access e).releases p) ∧
        (∀ p, ¬(InstructionObservation.access e).changesProtection p)

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes .elf
  reference := ∀ linked, (layoutRequirements linked).reference
  abi := ∀ linked, (layoutRequirements linked).abi
  memorySafety := ∀ linked, (layoutRequirements linked).memorySafety
  termination := ∀ linked, (layoutRequirements linked).termination
  concurrency := ∀ linked, (layoutRequirements linked).concurrency
  publicTrace := ∀ linked, (layoutRequirements linked).publicTrace
  disclosure := ∀ linked, (layoutRequirements linked).disclosure
  timing := ∀ linked, (layoutRequirements linked).timing
  effects := ∀ linked, (layoutRequirements linked).effects

end Discv5.IDSign.X86_64

namespace X86_64.discv5_id_sign

abbrev requirements := Discv5.IDSign.X86_64.requirements

end X86_64.discv5_id_sign
