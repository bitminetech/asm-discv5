import ImportedProofs.Discv5SendWhoareyouRISCV64.CallerFetch

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_delta)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

inductive Callee
  | copyHeader | ctr | copyIV | copyMasked | sendPacket

def Callee.site : Callee → Nat
  | .copyHeader => 98
  | .ctr => 112
  | .copyIV => 158
  | .copyMasked => 170
  | .sendPacket => 180

def Callee.displacement (binary : Binary) : Callee → Addr
  | .copyHeader => -8946#64
  | .ctr => match binary with
    | .runner => 12560#64
    | .node => 13744#64
  | .copyIV => -9006#64
  | .copyMasked => -9018#64
  | .sendPacket => -3332#64

def Callee.entryOffset (binary : Binary) (call : Callee) : Addr :=
  BitVec.ofNat 64 call.site + call.displacement binary

def Callee.target (binary : Binary) (base : Addr) (call : Callee) : Addr :=
  base + call.entryOffset binary

def Callee.resume (base : Addr) (call : Callee) : Addr :=
  base + BitVec.ofNat 64 (call.site + 4)

def Callee.operation (binary : Binary) (call : Callee) : Crypto.AES128CTR.RISCV64.Op :=
  .core (.core (.core (.jal 1#5 (call.displacement binary))))

def Callee.enter (binary : Binary) (base : Addr) (call : Callee) (s : CPU) : CPU :=
  { s.put 1#5 (call.resume base) with pc := call.target binary base }

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
theorem Callee.decoded (binary : Binary) (call : Callee) :
    binary.decode call.site = some (call.operation binary) := by
  cases binary <;> cases call <;> decide +kernel

theorem Callee.enter_state (binary : Binary) (base : Addr) (call : Callee) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 call.site) :
    (call.operation binary).step s = call.enter binary base s := by
  unfold Callee.operation
  simp only [Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Callee.enter, Callee.target, Callee.entryOffset, Callee.resume, pc,
    BitVec.add_assoc, BitVec.ofNat_add]

set_option maxHeartbeats 30000000 in
theorem Callee.retire {binary : Binary} {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} (call : Callee)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance 4).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance 4).pc) s)
    (code : binary.loaded base s)
    (pc : s.pc = base + BitVec.ofNat 64 call.site)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (Access.fetch s.pc 4).permitted s.mem = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ Fetched m 4 ast ∧ aesInstruction (4, ast) = some (call.operation binary) ∧
      VirtualState layout out (call.enter binary base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have siteSmall : call.site < 2^64 := by cases call <;> decide +kernel
  have decoded : binary.decode (s.pc - base).toNat = some (call.operation binary) := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt siteSmall]
    exact call.decoded binary
  have grants : ∀ a ∈ (call.operation binary).accesses s, a.permitted s.mem = true := by
    intro a found
    change a ∈ [Access.fetch s.pc 4] at found
    have eq := List.mem_singleton.mp found
    simpa only [eq] using allowed
  obtain ⟨ast, out, retired, width, instruction, result, stable, frame, effects⟩ :=
    Binary.retire (binary := binary) (layout := layout) (base := base) (s := s) (m := m)
      (op := call.operation binary) view profile nextProfile fetchAuthority data code decoded even executable grants
  rw [call.enter_state binary base s pc] at result
  exact ⟨ast, out, retired, width, instruction, result, stable, frame, effects⟩

end Discv5.SendWhoareyou.RISCV64
