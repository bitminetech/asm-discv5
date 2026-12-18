import Models.Discv5ShellOpenMacOS

namespace Discv5.ShellOpen.MacOS

open Discv5.Baseline

/-- Both address maps use the same archive. The public release certificate
selects the pinned node layout. Keep the independent Apple linker layout
explicit so its displacements cannot be mistaken for the release bytes. -/
inductive Build
  | pinned | localLink
  deriving DecidableEq

def imports : List Operation := [.errnoAddress, .socket, .setOption, .bind, .name, .close]

def symbol : Operation → String
  | .errnoAddress => "___error"
  | .socket => "_socket"
  | .setOption => "_setsockopt"
  | .bind => "_bind"
  | .name => "_getsockname"
  | .close => "_close"

structure Import (α : Type) where
  site : Nat
  stub : Address
  slot : Address
  helper : Address
  index : Nat
  stubCode : List α
  helperCode : List α
  binding : List UInt8

def encode64 (x : Address) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (x.toNat >>> (8 * i))

def Import.pack {α : Type} (encode : List α → List UInt8) (m : Import α) : List UInt8 :=
  [BitVec.ofNat 64 m.site, m.stub, m.slot, m.helper, BitVec.ofNat 64 m.index,
    BitVec.ofNat 64 m.binding.length].flatMap encode64 ++ encode m.stubCode ++
    encode m.helperCode ++ m.binding

def Import.recordValid {α : Type} (m : Import α) (op : Operation) (data : Address) : Bool :=
  let d := (m.slot - data).toNat
  let encoded := if d < 128 then [UInt8.ofNat d] else [UInt8.ofNat (128 + d % 128), UInt8.ofNat (d / 128)]
  decide (d < 16384) && m.binding ==
    ([0x73] ++ encoded ++ [0x11, 0x40] ++ (symbol op).toUTF8.data.toList ++ [0, 0x90, 0])

end Discv5.ShellOpen.MacOS
