import Proofs.Discv5ENRTextDecodeRISCV64DecodePlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

theorem decode_guard_frame {p : Placement} {s t : Machine} {base output remaining : Address}
    (frame : RamFrame p s t output) :
    RamFrame p s (decodeGuard t base remaining) output :=
  frame.branch (base+216#64) (base+306#64) (remaining = 0#64)

theorem decode_guard_from_platform {p : Placement} {s t : Machine} {base input output remaining : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+212#64)) (count : GPR.x19.get t = some remaining) :
    DecodeGuardGrant p t base remaining :=
  ⟨⟨platform.execution frame,pc⟩,count,even_code_target platform.entryAlignment 306 (by decide),
    (platform.profile _ (frame.writeRegister .nextPC (base+216#64) rfl)).1⟩

private theorem decode_input_frames {p : Placement} {s t : Machine} {base output remaining text : Address}
    (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (decodeGuard t base remaining) output ∧
    RamFrame p s (decodeLoaded t base remaining byte) output ∧
    RamFrame p s (decodeAdvanced t base remaining text byte) output ∧
    RamFrame p s (decodeRemaining t base remaining text byte) output ∧
    RamFrame p s (decodeReady t base remaining text byte) output := by
  have a : RamFrame p s (decodeGuard t base remaining) output := decode_guard_frame frame
  have b : RamFrame p s (decodeLoaded t base remaining byte) output :=
    a.writeLinear .x6 (byte.zeroExtend 64) (base+220#64) rfl
  have c : RamFrame p s (decodeAdvanced t base remaining text byte) output :=
    b.writeLinear .x9 (text+1#64) (base+222#64) rfl
  have d : RamFrame p s (decodeRemaining t base remaining text byte) output :=
    c.writeLinear .x19 (remaining-1#64) (base+224#64) rfl
  exact ⟨a,b,c,d,d.writeLinear .x28 26 (base+226#64) rfl⟩

theorem decode_input_frame {p : Placement} {s t : Machine} {base output remaining text : Address}
    (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (decodeReady t base remaining text byte) output :=
  (decode_input_frames frame byte).2.2.2.2

theorem decode_input_from_platform {p : Placement} {s t : Machine} {base input output remaining text : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (pc : t.regs.get? .PC = some (base+212#64)) (count : GPR.x19.get t = some remaining)
    (ptr : GPR.x9.get t = some text) (readable : Span (inputRegion p s input) text 1) :
    DecodeInputGrant p t base remaining text ∧
      SextetGrant p (decodeReady t base remaining text (decodeByte p t text)) base (decodeByte p t text) := by
  let byte := decodeByte p t text
  obtain ⟨a,b,c,d,e⟩ := decode_input_frames (base:=base) (remaining:=remaining) (text:=text) frame byte
  have readable := platform.read _ (a.writeRegister .nextPC (base+220#64) rfl) text 1 (.inl rfl) (by omega) (.inl readable)
  have bByte : GPR.x6.get (decodeLoaded t base remaining byte) = some (byte.zeroExtend 64) :=
    linear_get_same (decodeGuard t base remaining) .x6 _ (base+220#64) (by decide)
  have cByte : GPR.x6.get (decodeAdvanced t base remaining text byte) = some (byte.zeroExtend 64) :=
    (linear_get_other (decodeLoaded t base remaining byte) .x9 .x6 (text+1#64) (base+222#64) (by decide)).trans bByte
  have dByte : GPR.x6.get (decodeRemaining t base remaining text byte) = some (byte.zeroExtend 64) :=
    (linear_get_other (decodeAdvanced t base remaining text byte) .x19 .x6 (remaining-1#64) (base+224#64) (by decide)).trans cByte
  have eByte : GPR.x6.get (decodeReady t base remaining text byte) = some (byte.zeroExtend 64) :=
    (linear_get_other (decodeRemaining t base remaining text byte) .x28 .x6 26 (base+226#64) (by decide)).trans dByte
  have limit : GPR.x28.get (decodeReady t base remaining text byte) = some (26#64) :=
    linear_get_same (decodeRemaining t base remaining text byte) .x28 26 (base+226#64) (by decide)
  exact ⟨⟨decode_guard_from_platform platform frame pc count,ptr,platform.execution a,readable,
    platform.execution b,platform.execution c,platform.execution d⟩,
    sextet_from_platform platform e (read_put _ _ _) eByte limit⟩

theorem decode_input_keeps (s : Machine) (base remaining text : Address) (byte : BitVec 8) (r : GPR)
    (r6 : r ≠ .x6) (r9 : r ≠ .x9) (r19 : r ≠ .x19) (r28 : r ≠ .x28) :
    r.get (decodeReady s base remaining text byte) = r.get s := by
  have a := decode_guard_keeps s base remaining r
  have b : r.get (decodeLoaded s base remaining byte) = r.get s :=
    (linear_get_other (decodeGuard s base remaining) .x6 r _ _ r6).trans a
  have c : r.get (decodeAdvanced s base remaining text byte) = r.get s :=
    (linear_get_other (decodeLoaded s base remaining byte) .x9 r _ _ r9).trans b
  have d : r.get (decodeRemaining s base remaining text byte) = r.get s :=
    (linear_get_other (decodeAdvanced s base remaining text byte) .x19 r _ _ r19).trans c
  exact (linear_get_other (decodeRemaining s base remaining text byte) .x28 r _ _ r28).trans d

theorem decode_input_next_regs (s : Machine) (base remaining text : Address) (byte : BitVec 8) :
    GPR.x9.get (decodeReady s base remaining text byte) = some (text+1#64) ∧
      GPR.x19.get (decodeReady s base remaining text byte) = some (remaining-1#64) := by
  have ptr : GPR.x9.get (decodeAdvanced s base remaining text byte) = some (text+1#64) :=
    linear_get_same (decodeLoaded s base remaining byte) .x9 _ _ (by decide)
  have advanced : GPR.x9.get (decodeRemaining s base remaining text byte) = some (text+1#64) :=
    (linear_get_other (decodeAdvanced s base remaining text byte) .x19 .x9 _ _ (by decide)).trans ptr
  have count : GPR.x19.get (decodeRemaining s base remaining text byte) = some (remaining-1#64) :=
    linear_get_same (decodeAdvanced s base remaining text byte) .x19 _ _ (by decide)
  exact ⟨(linear_get_other (decodeRemaining s base remaining text byte) .x28 .x9 _ _ (by decide)).trans advanced,
    (linear_get_other (decodeRemaining s base remaining text byte) .x28 .x19 _ _ (by decide)).trans count⟩

end Discv5.ENRTextDecode.RISCV64
