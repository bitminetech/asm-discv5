import ImportedProofs.Secp256k1Sign.HashARM64

namespace Discv5.IDSign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

def invoke (layout : LinkLayout) (s : State) :=
  runDecoded (arguments ++ [.bl (BitVec.ofInt 64 (signOffset layout - 0x88))]) s

structure Dispatched (layout : LinkLayout) (base : Address) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 (signOffset layout)
  link : t.readReg64 .lr = base + 0x8c#64
  stack : t.sp = s.sp
  key : t.readReg64 .x0 = s.readReg64 .x19
  digest : t.readReg64 .x1 = s.sp + 160#64
  output : t.readReg64 .x2 = s.readReg64 .x24
  memory : t.mem = s.mem
  live : t.status = s.status

theorem dispatch (layout : LinkLayout) (base : Address) (s : State)
    (pc : s.pc = base + 0x7c#64) : Dispatched layout base s (invoke layout s) := by
  unfold invoke
  change Dispatched layout base s (runDecoded [mov (.gpr 0) (.gpr 19),address .x1 .sp 160,
    mov (.gpr 2) (.gpr 24),.bl (BitVec.ofInt 64 (signOffset layout - 0x88))] s)
  rw [run_cons,move_effect,run_cons,address_effect,run_cons,move_effect]
  constructor
  · change s.pc + 4#64 + 4#64 + 4#64 + BitVec.ofInt 64 (signOffset layout - 0x88) = _
    rw [pc]
    cases layout <;> simp only [BitVec.add_assoc] <;> rfl
  · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  all_goals rfl

theorem arguments_ready {layout base s t x} (h : Dispatched layout base s t)
    (input : AtSigner s.mem (s.readReg64 .x19) (s.sp + 160#64) x) :
    AtSigner t.mem (t.readReg64 .x0) (t.readReg64 .x1) x := by
  rw [h.memory,h.key,h.digest]
  exact input

end Discv5.IDSign.ARM64
