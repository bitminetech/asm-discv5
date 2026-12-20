import Models.Discv5IDSign

namespace Discv5.IDSign.RISCV64

/-- Undo the identity wrapper's local and external relocations to recover the
original object image. Each call pair relaxes to one linked JAL. -/
def archiveFrom (linked : LinkLayout) : List UInt8 :=
  let code := (bytes linked).set 0x2a 0x05 |>.set 0x2b 0x00
  let image := code.set 0x6b 0x10 |>.set 0x8a 0x01
  ([0x64, 0x5a, 0x4c, 0x42, 0x38, 0x2e] : List Nat).foldl
    (fun code off => code.take off ++ [0x97, 0, 0, 0, 0xe7, 0x80, 0, 0] ++ code.drop (off + 4)) image

def archiveBytes : List UInt8 := archiveFrom .linuxNode

theorem archive_from_layout (linked : LinkLayout) : archiveFrom linked = archiveBytes := by
  cases linked <;> decide +kernel

end Discv5.IDSign.RISCV64

namespace Discv5.IDSign.ARM64

/-- The COFF assembler leaves all six branch displacements for the linker.
ELF and Mach-O already resolve the five local calls. -/
def archiveFrom (coff : Bool) (linked : LinkLayout) : List UInt8 :=
  let slots : List Nat := if coff then [64,76,88,100,120,136] else [136]
  slots.foldl (fun code i => (((code.set i 0).set (i+1) 0).set (i+2) 0).set (i+3) 0x94) (bytes linked)

def archiveBytes (coff : Bool) := archiveFrom coff .linuxNode

theorem archive_from_layout (coff : Bool) (linked : LinkLayout) :
    archiveFrom coff linked = archiveBytes coff := by
  cases coff <;> cases linked <;> decide +kernel

end Discv5.IDSign.ARM64

namespace Discv5.IDSign.X86_64

inductive ObjectFormat where
  | elf
  | macho
  | coff

/-- Mach-O addresses the domain literal by a signed relocation relative to
packet_encode plus its in-section addend. COFF and ELF resolve it locally. -/
def archiveFrom (fmt : ObjectFormat) (linked : LinkLayout) : List UInt8 :=
  let slots : List Nat := match fmt with
    | .elf => [138]
    | _ => [48,64,80,96,119,138]
  let image := slots.foldl (fun code i =>
    (((code.set i 0).set (i+1) 0).set (i+2) 0).set (i+3) 0) (bytes linked)
  match fmt with
  | .macho => (((image.set 38 0x18).set 39 3).set 40 0).set 41 0
  | _ => image

def archiveBytes (fmt : ObjectFormat) := archiveFrom fmt .linuxNode

theorem archive_from_layout (fmt : ObjectFormat) (linked : LinkLayout) :
    archiveFrom fmt linked = archiveBytes fmt := by
  cases fmt <;> cases linked <;> decide +kernel

end Discv5.IDSign.X86_64
