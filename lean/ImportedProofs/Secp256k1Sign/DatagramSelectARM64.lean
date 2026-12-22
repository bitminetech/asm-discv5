import ImportedProofs.Secp256k1Sign.DatagramReset
import ImportedProofs.Secp256k1Sign.DatagramHandoffARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

attribute [local irreducible] Memory.write64 Memory.read64

private theorem test_effect (s : State) (second : Bool) :
    let t := runDecoded (testFlag second) s
    t.pc = s.pc + (if s.readReg64 .x21 = (if second then 1 else 0) then 8 else 16) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      incoming t = incoming s ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 .x21 = s.readReg64 .x21 := by
  dsimp only
  rw [flag_effect]
  dsimp only
  cases second <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
  all_goals refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first | rfl | (change s.pc + 4 + 4 = s.pc+8; rw [BitVec.add_assoc]; rfl)

attribute [local irreducible] runDecoded

def routed (s : State) :=
  let t := runDecoded (testFlag false) (runDecoded resetArgs s)
  if flag s = 0 then t else runDecoded (testFlag true) t

theorem route_effect (s : State) (base : Word) (pc : s.pc = base+144) (ok : MessageAccess s) :
    let t := routed s
    let p := incoming s
    t.pc = base + BitVec.ofNat 64 (site (fromFlag (s.mem.read64 (p+168))).edge) ∧
    t.mem = reset s.mem p ∧ t.status = s.status ∧ t.sp = s.sp ∧ incoming t = p ∧
    t.readReg64 .x0 = p := by
  obtain ⟨start,live,stack,memory,root,src,tag⟩ := reset_effect s ok
  have empty : emptyMessage s = reset s.mem (incoming s) := by
    simp only [emptyMessage,reset,writePrefix,BitVec.add_assoc]
    rfl
  have value : flag s = s.mem.read64 (incoming s+168) := by rw [flag,empty,reset_flag]
  obtain ⟨ip,mem,status,sp,ctx,arg,val⟩ := test_effect (runDecoded resetArgs s) false
  rw [tag,start,pc,BitVec.add_assoc] at ip
  simp only [Bool.false_eq_true,↓reduceIte] at ip
  rw [empty] at memory
  dsimp only [routed,fromFlag]
  rw [← value]
  by_cases zero : flag s = 0
  · rw [if_pos zero,BitVec.add_assoc] at ip
    rw [if_pos zero,if_pos zero]
    exact ⟨ip,mem.trans memory,status.trans live,sp.trans stack,ctx.trans root,arg.trans src⟩
  · rw [if_neg zero,BitVec.add_assoc] at ip
    rw [if_neg zero,if_neg zero]
    obtain ⟨ip',mem',status',sp',ctx',arg',_⟩ :=
      test_effect (runDecoded (testFlag false) (runDecoded resetArgs s)) true
    rw [val,tag,ip] at ip'
    simp only [↓reduceIte] at ip'
    refine ⟨?_,mem'.trans (mem.trans memory),status'.trans (status.trans live),
      sp'.trans (sp.trans stack),ctx'.trans (ctx.trans root),arg'.trans (arg.trans src)⟩
    split <;> rename_i h
    · rw [if_pos h,BitVec.add_assoc] at ip'; exact ip'
    · rw [if_neg h,BitVec.add_assoc] at ip'; exact ip'

end Discv5.OnDatagram.ARM64
