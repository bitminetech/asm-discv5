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
