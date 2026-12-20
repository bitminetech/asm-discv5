import ImportedProofs.Secp256k1Sign.RecordChangeSelectARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.IDVerify.ARM64 (run_cons move_effect address_effect)

set_option maxHeartbeats 3300000
set_option maxRecDepth 36000

attribute [local irreducible] runDecoded dispatch

def toEndpoint (s : State) := runDecoded [branch .endpoint] (runDecoded endpointArgs (dispatch s))

theorem enter_endpoint (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s = 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true) :
    let t := toEndpoint s
    t.pc = base - BitVec.ofNat 64 (distance .endpoint) ∧ t.readReg64 .lr = base + 88 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 16 ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  obtain ⟨ip,mem,live,sp,regs⟩ := dispatch_effect s base pc read
  rw [if_pos event] at ip
  have arg : (dispatch s).readReg64 .x19 = s.readReg64 .x19 := regs 19 (by decide)
  have state : (dispatch s).readReg64 .x20 = s.readReg64 .x20 := regs 20 (by decide)
  obtain ⟨nextIP,memory,stack,active,root,ptr⟩ := endpoint_args (dispatch s)
  rw [arg] at ptr
  rw [state] at root
  have atSite : (runDecoded endpointArgs (dispatch s)).pc = base + BitVec.ofNat 64 (site .endpoint) := by
    rw [nextIP,ip,BitVec.add_assoc];rfl
  rw [toEndpoint,call_effect .endpoint base _ atSite]
  refine ⟨rfl,?_,?_,?_,stack.trans sp,active.trans live,memory.trans mem⟩
  all_goals simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    atSite,site,BitVec.add_assoc] at root ptr ⊢
  all_goals assumption

def toEntry (s : State) := runDecoded [branch .entry] (runDecoded entryArgs (dispatch s))

theorem enter_entry (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s ≠ 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true) :
    let t := toEntry s
    t.pc = base - BitVec.ofNat 64 (distance .entry) ∧ t.readReg64 .lr = base + 116 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 24 ∧
    t.readReg64 .x2 = s.mem.read64 (s.readReg64 .x19 + 16) ∧
    t.readReg64 .x3 = s.readReg64 .x19 + 48 ∧
    t.readReg64 .x4 = s.mem.read64 (s.readReg64 .x19 + 40) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  obtain ⟨ip,mem,live,sp,regs⟩ := dispatch_effect s base pc read
  rw [if_neg event] at ip
  have arg : (dispatch s).readReg64 .x19 = s.readReg64 .x19 := regs 19 (by decide)
  have state : (dispatch s).readReg64 .x20 = s.readReg64 .x20 := regs 20 (by decide)
  obtain ⟨nextIP,memory,stack,active,root,ptr,n,data,k⟩ := entry_args (dispatch s)
    (by rw [mem,arg];exact key) (by rw [mem,arg];exact value)
  rw [arg] at ptr data
  rw [arg,mem] at n k
  rw [state] at root
  have atSite : (runDecoded entryArgs (dispatch s)).pc = base + BitVec.ofNat 64 (site .entry) := by
    rw [nextIP,ip,BitVec.add_assoc];rfl
  rw [toEntry,call_effect .entry base _ atSite]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,stack.trans sp,active.trans live,memory.trans mem⟩
  all_goals simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    atSite,site,BitVec.add_assoc] at root ptr n data k ⊢
  all_goals assumption

end Discv5.RecordChange.ARM64
