module

public import Spencer.Global.TiltEndpointPoly

@[expose] public section

/-! Six panels of constant tilt, then the unshifted tail. Each of the
thirteen endpoint certificates checks both extreme row coefficients. -/
namespace Spencer.Global.Tilt.Check295
open Spencer.Global.Bent (Poly)
set_option Elab.async false
set_option maxHeartbeats 10000000

def a00 : Poly := ⟨[29697],100000,by decide⟩
def b00 : Poly := ⟨[3253780375681],6250000000000,by decide⟩
def c00 : Poly := ⟨[30350334],64253519,by decide⟩
theorem check00 : valid a00 b00 c00 = true := by decide +kernel

def a01 : Poly := ⟨[29697],100000,by decide⟩
def b01 : Poly := ⟨[107266119642867],156250000000000,by decide⟩
def c01 : Poly := ⟨[936069238],1606337975,by decide⟩
theorem check01 : valid a01 b01 c01 = true := by decide +kernel

def a11 : Poly := ⟨[7899],50000,by decide⟩
def b11 : Poly := ⟨[128983307142867],156250000000000,by decide⟩
def c11 : Poly := ⟨[497963492,0,0,0],1606337975,by decide⟩
theorem check11 : valid a11 b11 c11 = true := by decide +kernel

def a12 : Poly := ⟨[7899],50000,by decide⟩
def b12 : Poly := ⟨[1126794658684597],1250000000000000,by decide⟩
def c12 : Poly := ⟨[541142059],1606337975,by decide⟩
theorem check12 : valid a12 b12 c12 = true := by decide +kernel

def a22 : Poly := ⟨[12187],100000,by decide⟩
def b22 : Poly := ⟨[1171932158684597],1250000000000000,by decide⟩
def c22 : Poly := ⟨[2504708801],9638027850,by decide⟩
theorem check22 : valid a22 b22 c22 = true := by decide +kernel

def a23 : Poly := ⟨[12187],100000,by decide⟩
def b23 : Poly := ⟨[1233176159679217],1250000000000000,by decide⟩
def c23 : Poly := ⟨[2633647261],9638027850,by decide⟩
theorem check23 : valid a23 b23 c23 = true := by decide +kernel

def a33 : Poly := ⟨[2519],25000,by decide⟩
def b33 : Poly := ⟨[1259563659679217],1250000000000000,by decide⟩
def c33 : Poly := ⟨[98975174],438092175,by decide⟩
theorem check33 : valid a33 b33 c33 = true := by decide +kernel

def a34 : Poly := ⟨[2519],25000,by decide⟩
def b34 : Poly := ⟨[658212823307007],625000000000000,by decide⟩
def c34 : Poly := ⟨[103474108],438092175,by decide⟩
theorem check34 : valid a34 b34 c34 = true := by decide +kernel

def a44 : Poly := ⟨[33],400,by decide⟩
def b44 : Poly := ⟨[669625323307007],625000000000000,by decide⟩
def c44 : Poly := ⟨[1129630],5841229,by decide⟩
theorem check44 : valid a44 b44 c44 = true := by decide +kernel

def a45 : Poly := ⟨[33],400,by decide⟩
def b45 : Poly := ⟨[1412621885990839],1250000000000000,by decide⟩
def c45 : Poly := ⟨[1193005],5841229,by decide⟩
theorem check45 : valid a45 b45 c45 = true := by decide +kernel

def a55 : Poly := ⟨[5773],100000,by decide⟩
def b55 : Poly := ⟨[1443584385990839],1250000000000000,by decide⟩
def c55 : Poly := ⟨[125222143],876184350,by decide⟩
theorem check55 : valid a55 b55 c55 = true := by decide +kernel

def a56 : Poly := ⟨[5773],100000,by decide⟩
def b56 : Poly := ⟨[1578737971550611],1250000000000000,by decide⟩
def c56 : Poly := ⟨[36883697],235073850,by decide⟩
theorem check56 : valid a56 b56 c56 = true := by decide +kernel

def a66 : Poly := ⟨[0],1,by decide⟩
def b66 : Poly := ⟨[1650900471550611],1250000000000000,by decide⟩
def c66 : Poly := ⟨[0],1,by decide⟩
theorem check66 : valid a66 b66 c66 = true := by decide +kernel

end Spencer.Global.Tilt.Check295
