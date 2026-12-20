import ImportedProofs.Secp256k1Sign.RecordChangeCallRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSelectRISCV64
import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

attribute [local irreducible] applyArgs

def toEndpoint (base : Addr) (s : CPU) :=
  entryState .endpoint base (applyArgs endpointArgs (applyArgs selectEvent s))

theorem enter_endpoint (s : CPU) (base : Addr) (pc : s.pc = base + 60) (event : kind s = 4#64) :
    let t := toEndpoint base s
    t.pc = base + relative .endpoint ∧ t.reg 1 = base + 80 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 16 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  obtain ⟨ip,mem,sp,ev,state,_⟩ := dispatch_effect s base pc
  rw [if_pos event] at ip
  obtain ⟨nextIP,memory,stack,root,ptr⟩ := endpoint_args (applyArgs selectEvent s)
  rw [ev] at ptr
  rw [state] at root
  rw [sp] at stack
  simp (config := {decide := true}) [toEndpoint,entryState,CPU.reg,CPU.put,CPU.advance,
    nextIP,ip,BitVec.add_assoc,memory,mem] at root ptr stack ⊢
  exact ⟨root,ptr,stack⟩

def toEntry (base : Addr) (s : CPU) :=
  entryState .entry base (applyArgs entryArgs (applyArgs selectEvent s))

theorem enter_entry (s : CPU) (base : Addr) (pc : s.pc = base + 60) (event : kind s ≠ 4#64) :
    let t := toEntry base s
    t.pc = base + relative .entry ∧ t.reg 1 = base + 100 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 9 + 24 ∧
    t.reg 12 = s.mem.read64 (s.reg 9 + 16) ∧ t.reg 13 = s.reg 9 + 48 ∧
    t.reg 14 = s.mem.read64 (s.reg 9 + 40) ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  obtain ⟨ip,mem,sp,ev,state,_⟩ := dispatch_effect s base pc
  rw [if_neg event] at ip
  obtain ⟨nextIP,memory,stack,root,ptr,n,data,k⟩ := entry_args (applyArgs selectEvent s)
  rw [ev] at ptr data
  rw [ev,mem] at n k
  rw [state] at root
  rw [sp] at stack
  simp (config := {decide := true}) [toEntry,entryState,CPU.reg,CPU.put,CPU.advance,
    nextIP,ip,BitVec.add_assoc,memory,mem] at root ptr n data k stack ⊢
  exact ⟨root,ptr,n,data,k,stack⟩

end Discv5.RecordChange.RISCV64
