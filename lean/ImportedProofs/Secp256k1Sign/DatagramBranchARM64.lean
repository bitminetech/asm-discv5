import ImportedProofs.Secp256k1Sign.DatagramDecision
import ImportedProofs.Secp256k1Sign.DatagramSelectARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

attribute [local irreducible] runDecoded routed Memory.read64

def checkResult (l : LinkLayout) (s : State) := runDecoded (block l .status) s

def decideRoute (l : LinkLayout) (s : State) :=
  let t := checkResult l s
  if s.readReg64 .x0 = 0#64 then routed t else t

theorem branch_effect {b : Buffers} {i : Input} (l : LinkLayout) (base : Word) (s : State)
    (pc : s.pc = base+140) (ctx : incoming s = b.scratch)
    (code : s.readReg64 .x0 = status i)
    (header : Flag (decodeSite l base b s.sp) i s.mem)
    (access : s.readReg64 .x0 = 0#64 → MessageAccess (checkResult l s)) :
    let t := decideRoute l s
    t.pc = base + BitVec.ofNat 64 (offset (nextBlock i)) ∧
    t.mem = afterStatus i s.mem b.scratch ∧ t.status = s.status ∧ t.sp = s.sp ∧
    incoming t = b.scratch ∧ (∀ d, reference i = some d → t.readReg64 .x0 = b.scratch) := by
  have checked := status_check l s base pc
  change checkResult l s = _ at checked
  dsimp only [decideRoute]
  cases result : reference i with
  | none =>
    have bad : s.readReg64 .x0 ≠ 0#64 := code ▸ (drop_status i).mpr result
    rw [if_neg bad,checked,if_neg bad,nextBlock,afterStatus,result]
    exact ⟨rfl,rfl,rfl,rfl,ctx,fun _ h => by cases h⟩
  | some d =>
    have good : s.readReg64 .x0 = 0#64 := code.trans (success_status result)
    rw [if_pos good] at checked
    have atReset : (checkResult l s).pc = base+144 := by rw [checked]; rfl
    obtain ⟨ip,mem,live,sp,root,arg⟩ := route_effect _ base atReset (access good)
    have pick := block_success result (show Flag (b.decoder _ _ _) i s.mem from header)
    rw [checked] at ip mem live sp root arg
    change (routed (s.setPC (base+144))).pc =
      base + BitVec.ofNat 64 (site (fromFlag (s.mem.read64 (incoming s+168))).edge) at ip
    rw [ctx] at ip
    rw [if_pos good,checked,pick,afterStatus,result]
    exact ⟨ip,by rw [← ctx]; exact mem,live,sp,root.trans ctx,fun _ _ => arg.trans ctx⟩

end Discv5.OnDatagram.ARM64
