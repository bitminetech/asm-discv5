import Proofs.Baseline
import ImportedProofs.Discv5HashX86_64.Execution

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg byteView)
open Crypto.ARM64.Imported (memoryBytes32)

def digestMatches (s out : Cpu) (n : Nat) : Prop :=
  out.regs.get .rax = BitVec.ofNat 64 (reference (s.regs.get .rcx) (messageAt s n)).1 ∧
  memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (reference (s.regs.get .rcx) (messageAt s n)).2.map UInt8.toBitVec

def modeledABI (s out : Cpu) : Prop :=
  out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    platformState out = platformState s

def instructionBound (s : Cpu) : Nat := if s.regs.get .rcx = 0#64 then 25334 else 60333

def requirements : Discv5.Baseline.Requirements where
  image := archive.toList
  reference := ∀ base sha keccak shaWord keccakWord s out n authority trace,
    Entry base sha keccak shaWord keccakWord s n authority →
    Completed base sha keccak shaWord keccakWord s out n trace → digestMatches s out n
  abi := ∀ base sha keccak shaWord keccakWord s out n authority trace,
    Entry base sha keccak shaWord keccakWord s n authority →
    Completed base sha keccak shaWord keccakWord s out n trace → modeledABI s out
  memorySafety := ∀ base sha keccak shaWord keccakWord s out n authority trace,
    Entry base sha keccak shaWord keccakWord s n authority →
    Completed base sha keccak shaWord keccakWord s out n trace →
    (∀ p, ¬(writableStack s).Contains p → ¬(digestOutput s).Contains p → out.mem.read p = s.mem.read p) ∧
    ∀ e ∈ allEvents base sha keccak s n trace,
      CallAccess (scope s n base sha keccak) (ReportedAccess e.1 e.2.1 e.2.2) ∧
      (∀ p, (ReportedAccess e.1 e.2.1 e.2.2).reads p → authority.readable p) ∧
      ∀ p, (ReportedAccess e.1 e.2.1 e.2.2).writes p → authority.writable p
  termination :=
    (∀ base sha keccak shaWord keccakWord s n authority, Entry base sha keccak shaWord keccakWord s n authority →
      ∃ out trace, Completed base sha keccak shaWord keccakWord s out n trace ∧ out.ms = none ∧
        out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
        (allEvents base sha keccak s n trace).length ≤ instructionBound s) ∧
    ∀ base sha keccak shaWord keccakWord s l r n x y,
      Completed base sha keccak shaWord keccakWord s l n x →
      Completed base sha keccak shaWord keccakWord s r n y → l = r ∧ x = y
  concurrency := ∀ base sha keccak shaWord keccakWord s serial n authority trace,
    Entry base sha keccak shaWord keccakWord s n authority →
    Completed base sha keccak shaWord keccakWord s serial n trace →
    (∀ e ∈ allEvents base sha keccak s n trace, ∀ peer,
      EnvironmentAccess (scope s n base sha keccak) peer →
      ¬DataRace (ReportedAccess e.1 e.2.1 e.2.2) peer) ∧
    ∀ (env : Environment (scope s n base sha keccak)) tick,
      ∃ out, Runs base sha keccak shaWord keccakWord s out n env tick trace ∧
        modeledABI s out ∧ digestMatches s out n ∧ out.ms = none
  publicTrace := ∀ base sha keccak shaWord keccakWord s t l r n x y,
    SamePublic s t →
    Completed base sha keccak shaWord keccakWord s l n x →
    Completed base sha keccak shaWord keccakWord t r n y →
    allEvents base sha keccak s n x = allEvents base sha keccak t n y
  disclosure := ∀ base sha keccak shaWord keccakWord s t l r n leftAuthority rightAuthority x y,
    Entry base sha keccak shaWord keccakWord s n leftAuthority →
    Entry base sha keccak shaWord keccakWord t n rightAuthority →
    s.regs.get .rcx = t.regs.get .rcx → messageAt s n = messageAt t n →
    Completed base sha keccak shaWord keccakWord s l n x →
    Completed base sha keccak shaWord keccakWord t r n y →
    memoryBytes32 (byteView l.mem) (s.regs.get .rdx) = memoryBytes32 (byteView r.mem) (t.regs.get .rdx)
  timing := ∀ (cost : Event → Nat) base sha keccak shaWord keccakWord s t l r n x y,
    SamePublic s t →
    Completed base sha keccak shaWord keccakWord s l n x →
    Completed base sha keccak shaWord keccakWord t r n y →
    ((allEvents base sha keccak s n x).map cost).sum =
      ((allEvents base sha keccak t n y).map cost).sum
  effects := ∀ base sha keccak shaWord keccakWord s out n authority trace,
    Entry base sha keccak shaWord keccakWord s n authority →
    Completed base sha keccak shaWord keccakWord s out n trace →
    platformState out = platformState s ∧
    ∀ e ∈ allEvents base sha keccak s n trace, ∀ p,
      ¬(ReportedAccess e.1 e.2.1 e.2.2).releases p ∧
      ¬(ReportedAccess e.1 e.2.1 e.2.2).changesProtection p

end Discv5.Hash.X86_64
