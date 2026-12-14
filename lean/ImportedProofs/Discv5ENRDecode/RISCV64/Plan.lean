import ImportedProofs.Discv5ENRDecode.RISCV64.SequenceHead

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


structure Plan where
  steps : Nat
  obs : List Access

def Plan.join (a b : Plan) : Plan := ⟨a.steps + b.steps, a.obs ++ b.obs⟩
infixl:63 " +++ " => Plan.join

def Follows (linked : LinkedImage) (s : CPU) (p : Plan) (t : CPU) : Prop :=
  LocalRun linked s p.steps p.obs t

variable {linked : LinkedImage} {s t u : CPU} {b : Block} {p q : Plan}

theorem Follows.thenPath (left : Follows linked s p t) (right : Follows linked t q u) :
    Follows linked s (p +++ q) u := LocalRun.thenRun left right

theorem Follows.permissions (path : Follows linked s p t) : SamePermission s t := by
  obtain ⟨_, run, _⟩ := path
  exact run.permissions

theorem Executed.follows (e : Executed linked s b t)
    (length : (b.code linked).length = p.steps) (events : b.trace linked s = p.obs) :
    Follows linked s p t := by
  unfold Follows
  rw [← length, ← events]
  exact e.run

def plan102 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 102#64) 4⟩

def plan106 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨7, fetchGranules (linkedAddress linked + 106#64) 4 ++
    (fetchGranules (linkedAddress linked + 110#64) 4 ++ [.read ((tableRegion s).base + 8#64) .double]) ++
    fetchGranules (linkedAddress linked + 114#64) 4 ++
    (fetchGranules (linkedAddress linked + 118#64) 4 ++ [.read ((tableRegion s).base + 16#64) .double]) ++
    (fetchGranules (linkedAddress linked + 122#64) 4 ++ [.read ((tableRegion s).base + 24#64) .double]) ++
    fetchGranules (linkedAddress linked + 126#64) 2 ++
    fetchGranules (linkedAddress linked + 128#64) 4⟩

def plan132 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 132#64) 2 ++
    fetchGranules (linkedAddress linked + 134#64) 4⟩

def plan138 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨4, fetchGranules (linkedAddress linked + 138#64) 4 ++
    (fetchGranules (linkedAddress linked + 142#64) 4 ++ [.read (rowBase s 0 + 32#64) .double]) ++
    fetchGranules (linkedAddress linked + 146#64) 2 ++
    fetchGranules (linkedAddress linked + 148#64) 4⟩

def plan152 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨3, (fetchGranules (linkedAddress linked + 152#64) 4 ++ [.read (rowBase s 1 + 16#64) .double]) ++
    fetchGranules (linkedAddress linked + 156#64) 4 ++
    fetchGranules (linkedAddress linked + 160#64) 4⟩

def plan164 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨3, (fetchGranules (linkedAddress linked + 164#64) 2 ++ [.write (frameBase s + 120#64) .double]) ++
    fetchGranules (linkedAddress linked + 166#64) 2 ++
    fetchGranules (linkedAddress linked + 168#64) 4⟩

def plan172 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨4, fetchGranules (linkedAddress linked + 172#64) 4 ++
    (fetchGranules (linkedAddress linked + 176#64) 4 ++ [.read (rowBase s 0 + 64#64) .double]) ++
    fetchGranules (linkedAddress linked + 180#64) 2 ++
    fetchGranules (linkedAddress linked + 182#64) 4⟩

def plan186 (linked : LinkedImage) (s : CPU) : Plan :=
  ⟨5, (fetchGranules (linkedAddress linked + 186#64) 4 ++ [.read (rowBase s 2 + 8#64) .double]) ++
    fetchGranules (linkedAddress linked + 190#64) 2 ++
    (fetchGranules (linkedAddress linked + 192#64) 4 ++ [.read (rowBase s 2 + 16#64) .double]) ++
    fetchGranules (linkedAddress linked + 196#64) 2 ++
    fetchGranules (linkedAddress linked + 198#64) 4⟩

def plan202 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 202#64) 4⟩

def plan206 (linked : LinkedImage) (p : Addr) : Plan :=
  ⟨2, (fetchGranules (linkedAddress linked + 206#64) 4 ++ [.read p .byte]) ++
    fetchGranules (linkedAddress linked + 210#64) 4⟩

def plan214 (linked : LinkedImage) : Plan :=
  ⟨2, fetchGranules (linkedAddress linked + 214#64) 2 ++
    fetchGranules (linkedAddress linked + 216#64) 2⟩

end Discv5.ENRDecode.RISCV64
