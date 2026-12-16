import Proofs.Discv5PacketEncodeRISCV64Byte

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)

def version1 (p : Placement) (s : Machine) (base addr : Address) :=
  putByte (s) (base+162#64) (p.physical (addr + 0#64)) ((0#64).setWidth 8)
def version2 (p : Placement) (s : Machine) (base addr : Address) :=
  advanceData (version1 p s base addr) (base+164#64) .x5 1#64
def version3 (p : Placement) (s : Machine) (base addr : Address) :=
  putByte (version2 p s base addr) (base+168#64) (p.physical (addr + 1#64)) ((1#64).setWidth 8)
def versionWritten (p : Placement) (s : Machine) (base addr flag : Address) :=
  putByte (version3 p s base addr) (base+172#64) (p.physical (addr + 2#64)) ((flag).setWidth 8)

def versionTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base addr : Address) :
    List (Machine × Site) :=
  [(s, siteAt linked 56),
   (version1 p s base addr, siteAt linked 57),
   (version2 p s base addr, siteAt linked 58),
   (version3 p s base addr, siteAt linked 59)]

theorem version_path {addr flag : Address}
    (start : s.regs.get? .PC = some (sitePC linked base 56))
    (dst : s.regs.get? .x10 = some addr)
    (kind : s.regs.get? .x22 = some flag)
    (ready0 : Ready linked p (s) base stop)
    (write0 : OrdinaryByteWrite (put (s) .nextPC (fallPC linked base 56))
      (addr + 0#64) (p.physical (addr + 0#64)))
    (ready1 : Ready linked p (version1 p s base addr) base stop)
    (ready2 : Ready linked p (version2 p s base addr) base stop)
    (write2 : OrdinaryByteWrite (put (version2 p s base addr) .nextPC (fallPC linked base 58))
      (addr + 1#64) (p.physical (addr + 1#64)))
    (ready3 : Ready linked p (version3 p s base addr) base stop)
    (write3 : OrdinaryByteWrite (put (version3 p s base addr) .nextPC (fallPC linked base 59))
      (addr + 2#64) (p.physical (addr + 2#64))) :
    let t := versionWritten p s base addr flag
    BodyReplay linked base stop s (versionTrace linked p s base addr) t ∧
    t.regs.get? .PC = some (sitePC linked base 60) ∧
    t.regs.get? .x10 = some addr := by
  let u1 := version1 p s base addr
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 56)] u1 := by
    have run := store_byte ready0 56 start (.Regidx 0) (.Regidx 10) 0 addr
      0#64 rfl dst rfl write0
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d1 : u1.regs.get? .x10 = some addr := by
    change (put (put s .nextPC (base+162#64)) .PC (base+162#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),dst]
  have k1 : u1.regs.get? .x22 = some flag := by
    change (put (put s .nextPC (base+162#64)) .PC (base+162#64)).regs.get? .x22 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),kind]
  let u2 := version2 p s base addr
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 57)] u2 := by
    have run := add_register_immediate ready1 57 (read_put _ _ _) (.Regidx 0) (.Regidx 5) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d2 : u2.regs.get? .x10 = some addr := by
    change (put (put (put u1 .nextPC (base+164#64)) .x5 1#64) .PC (base+164#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d1]
  have k2 : u2.regs.get? .x22 = some flag := by
    change (put (put (put u1 .nextPC (base+164#64)) .x5 1#64) .PC (base+164#64)).regs.get? .x22 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),k1]
  let u3 := version3 p s base addr
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 58)] u3 := by
    have value : u2.regs.get? .x5 = some 1#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := store_byte ready2 58 (read_put _ _ _) (.Regidx 5) (.Regidx 10) 1 addr
      1#64 rfl d2 value write2
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d3 : u3.regs.get? .x10 = some addr := by
    change (put (put u2 .nextPC (base+168#64)) .PC (base+168#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d2]
  have k3 : u3.regs.get? .x22 = some flag := by
    change (put (put u2 .nextPC (base+168#64)) .PC (base+168#64)).regs.get? .x22 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),k2]
  let u4 := versionWritten p s base addr flag
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 59)] u4 := by
    have run := store_byte ready3 59 (read_put _ _ _) (.Regidx 22) (.Regidx 10) 2 addr
      flag rfl d3 k3 write3
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d4 : u4.regs.get? .x10 = some addr := by
    change (put (put u3 .nextPC (base+172#64)) .PC (base+172#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d3]
  exact ⟨e0.append (e1.append (e2.append (e3))),read_put _ _ _,d4⟩

def authWidths1 (_p : Placement) (s : Machine) (base _addr : Address) :=
  advanceData (s) (base+230#64) .x5 64#64
def authWidths2 (p : Placement) (s : Machine) (base addr : Address) :=
  putByte (authWidths1 p s base addr) (base+234#64) (p.physical (addr + 0#64)) ((64#64).setWidth 8)
def authWidths3 (p : Placement) (s : Machine) (base addr : Address) :=
  advanceData (authWidths2 p s base addr) (base+238#64) .x5 33#64
def authWidthsWritten (p : Placement) (s : Machine) (base addr : Address) :=
  putByte (authWidths3 p s base addr) (base+242#64) (p.physical (addr + 1#64)) ((33#64).setWidth 8)

def authWidthsTrace (linked : LinkedImage) (p : Placement) (s : Machine) (base addr : Address) :
    List (Machine × Site) :=
  [(s, siteAt linked 76),
   (authWidths1 p s base addr, siteAt linked 77),
   (authWidths2 p s base addr, siteAt linked 78),
   (authWidths3 p s base addr, siteAt linked 79)]

theorem authWidths_path {addr : Address}
    (start : s.regs.get? .PC = some (sitePC linked base 76))
    (dst : s.regs.get? .x10 = some addr)
    (ready0 : Ready linked p (s) base stop)
    (ready1 : Ready linked p (authWidths1 p s base addr) base stop)
    (write1 : OrdinaryByteWrite (put (authWidths1 p s base addr) .nextPC (fallPC linked base 77))
      (addr + 0#64) (p.physical (addr + 0#64)))
    (ready2 : Ready linked p (authWidths2 p s base addr) base stop)
    (ready3 : Ready linked p (authWidths3 p s base addr) base stop)
    (write3 : OrdinaryByteWrite (put (authWidths3 p s base addr) .nextPC (fallPC linked base 79))
      (addr + 1#64) (p.physical (addr + 1#64))) :
    let t := authWidthsWritten p s base addr
    BodyReplay linked base stop s (authWidthsTrace linked p s base addr) t ∧
    t.regs.get? .PC = some (sitePC linked base 80) ∧
    t.regs.get? .x10 = some addr := by
  let u1 := authWidths1 p s base addr
  have e0 : BodyReplay linked base stop s [(s,siteAt linked 76)] u1 := by
    have run := add_register_immediate ready0 76 start (.Regidx 0) (.Regidx 5) 64 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d1 : u1.regs.get? .x10 = some addr := by
    change (put (put (put s .nextPC (base+230#64)) .x5 64#64) .PC (base+230#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),dst]
  let u2 := authWidths2 p s base addr
  have e1 : BodyReplay linked base stop u1 [(u1,siteAt linked 77)] u2 := by
    have value : u1.regs.get? .x5 = some 64#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := store_byte ready1 77 (read_put _ _ _) (.Regidx 5) (.Regidx 10) 0 addr
      64#64 rfl d1 value write1
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d2 : u2.regs.get? .x10 = some addr := by
    change (put (put u1 .nextPC (base+234#64)) .PC (base+234#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d1]
  let u3 := authWidths3 p s base addr
  have e2 : BodyReplay linked base stop u2 [(u2,siteAt linked 78)] u3 := by
    have run := add_register_immediate ready2 78 (read_put _ _ _) (.Regidx 0) (.Regidx 5) 33 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d3 : u3.regs.get? .x10 = some addr := by
    change (put (put (put u2 .nextPC (base+238#64)) .x5 33#64) .PC (base+238#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d2]
  let u4 := authWidthsWritten p s base addr
  have e3 : BodyReplay linked base stop u3 [(u3,siteAt linked 79)] u4 := by
    have value : u3.regs.get? .x5 = some 33#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := store_byte ready3 79 (read_put _ _ _) (.Regidx 5) (.Regidx 10) 1 addr
      33#64 rfl d3 value write3
    rw [fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have d4 : u4.regs.get? .x10 = some addr := by
    change (put (put u3 .nextPC (base+242#64)) .PC (base+242#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),d3]
  exact ⟨e0.append (e1.append (e2.append (e3))),read_put _ _ _,d4⟩

end Discv5.PacketEncode.RISCV64
