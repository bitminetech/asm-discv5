import ImportedProofs.Secp256k1Sign.RecordChangeRouteARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.IDVerify.ARM64 (run_cons move_effect address_effect)

set_option maxHeartbeats 4400000
set_option maxRecDepth 40000

structure Pointers (s t : State) : Prop where
  root : t.readReg64 .x20 = s.readReg64 .x20
  tmp : t.readReg64 .x21 = s.readReg64 .x21
  scratch : t.readReg64 .x28 = s.readReg64 .x28

theorem Pointers.trans {s t u : State} (a : Pointers s t) (b : Pointers t u) : Pointers s u :=
  ⟨b.root.trans a.root,b.tmp.trans a.tmp,b.scratch.trans a.scratch⟩

theorem entry_pointers (s : State)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true) :
    Pointers s (runDecoded entryArgs s) := by
  constructor
  all_goals dsimp only [entryArgs]
  all_goals rw [run_cons,move_effect,run_cons,address_effect,run_cons]
  all_goals unfold Reg.x2 Reg.x4 Reg.x19
  all_goals rw [read_word _ 2#5 19#5 16 (by decide),run_cons,address_effect,read_word _ 4#5 19#5 40 (by decide)]
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc] <;> first | exact key | exact value

theorem endpoint_pointers (s : State) :
    Pointers s (runDecoded endpointArgs s) := by
  constructor
  all_goals dsimp only [endpointArgs]
  all_goals rw [run_cons,move_effect,address_effect]
  all_goals simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,BitVec.add_assoc]

attribute [local irreducible] runDecoded dispatch

theorem entry_keeps (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s ≠ 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true) :
    Pointers s (toEntry s) := by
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
  have hold := entry_pointers (dispatch s) (by rw [mem,arg];exact key) (by rw [mem,arg];exact value)
  exact Pointers.trans (t := dispatch s) ⟨regs 20 (by decide),regs 21 (by decide),regs 28 (by decide)⟩ ⟨hold.root,hold.tmp,hold.scratch⟩

theorem endpoint_keeps (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s = 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true) :
    Pointers s (toEndpoint s) := by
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
  have hold := endpoint_pointers (dispatch s)
  exact Pointers.trans (t := dispatch s) ⟨regs 20 (by decide),regs 21 (by decide),regs 28 (by decide)⟩ ⟨hold.root,hold.tmp,hold.scratch⟩

end Discv5.RecordChange.ARM64
