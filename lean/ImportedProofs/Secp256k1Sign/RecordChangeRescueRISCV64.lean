import ImportedProofs.Secp256k1Sign.RecordChangeRestoreRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelRISCV64

namespace Discv5.RecordChange.RISCV64.Recovery

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

structure Loan (layout : TranslatedMemory) (p : Placement) (s : CPU) (m : RegisterMachine) : Prop where
  save : SaveGrant layout p s m
  journal : ∀ i < 1544, layout.observed (tmpPtr s + BitVec.ofNat 64 i)
  unique : ∀ i < 2096, ∀ j < 2096, p.physical (rootPtr s + BitVec.ofNat 64 i) =
    p.physical (rootPtr s + BitVec.ofNat 64 j) → i = j
  dataOnly : (codeRegion (copyPC s)).Disjoint (srcLoan s)
  back : Sail.BitVec.access (s.pc + 152) 0 = 0#1
  resume : p.executable (s.pc + 152)
  outside : ¬(codeRegion (copyPC s)).Contains (s.pc + 152)

theorem Loan.grant {layout : TranslatedMemory} {p : Placement} {s t : CPU} {m n : RegisterMachine}
    {live : Addr → Prop} (a : Loan layout p s m)
    (frame : Retained live (virtualMemory p m) (virtualMemory p n))
    (span : covers live (copyPC s) imageBytes.length)
    (mapped : VirtualState layout n (toRestore s.pc t))
    (ram : LinuxBoundary p n (codeRegion (copyPC s)) (dstLoan s) (srcLoan s))
    (ip : t.pc = s.pc + 138) (stack : t.reg 2 = frameSP s)
    (state : root t = rootPtr s) (tmp : buffer t = tmpPtr s) :
    Grant layout p s.pc t n := by
  have output : dest t = srcLoan s := by rw [dest,state];rfl
  have journal : origin t = dstLoan s := by rw [origin,tmp];rfl
  have code : CodeLoaded p (target s.pc) n :=
    fun i => (frame _ (span i.val i.isLt)).trans (a.save.loaded i)
  refine ⟨ip,mapped,a.save.physical,?_,?_,?_,code,a.save.text,?_,?_,?_,?_,a.save.aligned,
    ?_,a.back,a.resume,a.outside,?_⟩
  · rw [state];exact a.save.visible
  · rw [tmp];exact a.journal
  · rw [state];exact a.unique
  · rw [journal];exact a.save.dst
  · rw [output];exact a.save.src
  · rw [journal,output];exact fun q h bad => a.save.buffers q bad h
  · rw [output];exact a.dataOnly
  · rw [stack];exact a.save.stack
  · rw [journal,output];exact ram

end Discv5.RecordChange.RISCV64.Recovery
